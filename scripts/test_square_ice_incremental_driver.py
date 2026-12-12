import copy
import json
import os
import re
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import verify_square_ice_additions_batched as batch
import verify_square_ice_additions_incremental as inc

OK = b"'X' depends on axioms: [propext, Classical.choice, Quot.sound]\n"

class Fixture:
    def __init__(self, root):
        self.root = root
        (root / 'SquareIce').mkdir(parents=True)
        (root / 'tests/square_ice').mkdir(parents=True)
        (root / 'SquareIce.lean').write_text('import SquareIce.A\nimport SquareIce.B\n')
        (root / 'SquareIce/A.lean').write_text('module\nimport SquareIce.C\nprivate theorem privateOne : True := by trivial\n')
        (root / 'SquareIce/B.lean').write_text('import SquareIce.C\n')
        (root / 'SquareIce/C.lean').write_text('theorem base : True := by trivial\n')
        (root / 'SquareIce/Independent.lean').write_text('theorem independent : True := by trivial\n')
        (root / 'tests/square_ice/Client.lean').write_text('import SquareIce.C\n')
        (root / 'scripts').mkdir()
        (root / 'scripts/verify_square_ice_additions.py').write_text(
            'AUDITS = ["One.lean", "Two.lean", "Three.lean"]\n')
        for name, dep in [('One', 'A'), ('Two', 'B'), ('Three', 'Independent')]:
            (root / f'tests/square_ice/{name}.lean').write_text(
                f'import SquareIce.{dep}\n#print axioms SquareIce.base\n')
        for module in ('SquareIce', 'SquareIce/A', 'SquareIce/B', 'SquareIce/C',
                       'SquareIce/Independent', 'tests/square_ice/Client'):
            primary = root / '.lake/build/lib/lean' / (module + '.olean')
            primary.parent.mkdir(parents=True, exist_ok=True)
            primary.write_bytes(b'olean:' + module.encode())
            if module == 'SquareIce/A':
                for suffix in ('.olean.server', '.olean.private', '.ir', '.ir.sig'):
                    primary.with_suffix(suffix).write_bytes(b'companion' + suffix.encode())
        self.env = {'fixture_environment': 'exact', 'jobs': 2, 'batch_size': 32,
                    'audit_root': str(root), 'git_head': '1' * 40,
                    'accepted_immutable_commit': True}

    def state(self, names=('One.lean', 'Two.lean', 'Three.lean')):
        with mock.patch.object(inc, 'current_environment', return_value=copy.deepcopy(self.env)):
            return inc.current_state(self.root, {}, mock.MagicMock(), self.root / 'work', list(names))

    def groups(self):
        return [('bundle', 0, ['One.lean', 'Two.lean']), ('single', 1, ['Three.lean'])]

    def baseline(self, cache, state=None):
        state = state or self.state()
        results = {}
        for kind, _, names in self.groups():
            outputs = {name: (OK + f'-- {name}\n'.encode()).decode() for name in names}
            results[(kind, tuple(names))] = mock.Mock(outputs=outputs)
        inc.save_receipt(cache, state, self.groups(), results, {})
        return state

class CacheTests(unittest.TestCase):
    def setUp(self):
        temp_parent = inc.ROOT / '.lake/build'
        temp_parent.mkdir(parents=True, exist_ok=True)
        self.dir = tempfile.TemporaryDirectory(dir=temp_parent)
        self.addCleanup(self.dir.cleanup)
        self.fixture = Fixture(Path(self.dir.name) / 'root')
        self.cache = Path(self.dir.name) / 'cache'
        self.fixture.baseline(self.cache)

    def plan(self, state=None):
        return inc.cache_plan(self.cache, state or self.fixture.state(), self.fixture.groups(), True)

    def test_exact_match_reuses_bundles_and_independents(self):
        reused, reasons = self.plan()
        self.assertEqual(len(reused), 2)
        self.assertIn(('bundle', ('One.lean', 'Two.lean')), reused)
        self.assertIn(('single', ('Three.lean',)), reused)

    def test_artifact_change_only_refreshes_its_bundle(self):
        path = self.fixture.root / '.lake/build/lib/lean/SquareIce/B.olean'
        path.write_bytes(b'changed compiled artifact')
        reused, _ = self.plan()
        self.assertNotIn(('bundle', ('One.lean', 'Two.lean')), reused)
        self.assertIn(('single', ('Three.lean',)), reused)

    def test_modular_companion_must_be_regular_and_nonempty(self):
        path = self.fixture.root / '.lake/build/lib/lean/SquareIce/A.olean.private'
        path.write_bytes(b'')
        self.assertEqual(len(self.plan()[0]), 1)
        path.write_bytes(b'companion.olean.private')
        path.unlink()
        path.symlink_to(self.fixture.root / '.lake/build/lib/lean/SquareIce/B.olean')
        self.assertEqual(len(self.plan()[0]), 1)

    def test_missing_artifact_never_reused(self):
        (self.fixture.root / '.lake/build/lib/lean/SquareIce/B.olean').unlink()
        reused, _ = self.plan()
        self.assertEqual(len(reused), 1)
        self.assertIn(('single', ('Three.lean',)), reused)

    def test_private_and_transitive_source_changes_invalidate_bundle(self):
        path = self.fixture.root / 'SquareIce/A.lean'
        path.write_text(path.read_text().replace('privateOne', 'privateTwo'))
        self.assertEqual(len(self.plan()[0]), 1)
        path = self.fixture.root / 'SquareIce/C.lean'
        path.write_text(path.read_text() + '\ntheorem changed : True := by trivial\n')
        self.assertEqual(len(self.plan()[0]), 1)

    def test_audit_client_dependency_changes_invalidate_closure(self):
        client = self.fixture.root / 'tests/square_ice/Client.lean'
        one = self.fixture.root / 'tests/square_ice/One.lean'
        one.write_text('import tests.square_ice.Client\n' + one.read_text())
        self.assertEqual(len(self.plan()[0]), 1)
        client.write_text(client.read_text() + '\ntheorem changedClient : True := by trivial\n')
        self.assertEqual(len(self.plan()[0]), 1)

    def test_environment_change_refreshes_every_group(self):
        state = self.fixture.state()
        state['environment'] = {'different': True}
        self.assertEqual(self.plan(state)[0], {})

    def test_missing_or_unrelated_immutable_head_refreshes_everything(self):
        state = self.fixture.state()
        state['environment']['accepted_immutable_commit'] = False
        self.assertEqual(self.plan(state)[0], {})
        state = self.fixture.state()
        state['environment']['git_head'] = '2' * 40
        self.assertEqual(self.plan(state)[0], {})

    def test_corrupt_or_missing_cached_log_refreshes_every_group(self):
        receipt = json.loads((self.cache / 'receipt.json').read_text())
        blob = receipt['execution_groups'][0]['logs']['One.lean']['log_blob']
        (self.cache / blob).write_bytes(b'corrupt')
        self.assertEqual(self.plan()[0], {})
        for path in (self.cache / 'blobs').glob('*.log'):
            path.unlink()
        self.assertEqual(self.plan()[0], {})

    def test_nonstandard_cached_axiom_refused(self):
        receipt = json.loads((self.cache / 'receipt.json').read_text())
        record = receipt['execution_groups'][1]['logs']['Three.lean']
        (self.cache / record['log_blob']).write_bytes(b"'X' depends on axioms: [custom]\n")
        self.assertEqual(self.plan()[0], {})

    def test_new_audit_does_not_invalidate_unchanged_existing_groups(self):
        root = self.fixture.root
        (root / 'SquareIce/Four.lean').write_text('theorem four : True := by trivial\n')
        art = root / '.lake/build/lib/lean/SquareIce/Four.olean'
        art.write_bytes(b'four')
        (root / 'tests/square_ice/Four.lean').write_text('import SquareIce.Four\n#print axioms SquareIce.base\n')
        state = self.fixture.state(('One.lean', 'Two.lean', 'Three.lean', 'Four.lean'))
        items = self.fixture.groups() + [('single', 2, ['Four.lean'])]
        reused, _ = inc.cache_plan(self.cache, state, items, True)
        self.assertEqual(len(reused), 2)
        self.assertNotIn(('single', ('Four.lean',)), reused)

    def test_changed_group_membership_never_uses_old_bundle(self):
        items = [('bundle', 0, ['One.lean']), ('single', 1, ['Two.lean']), ('single', 2, ['Three.lean'])]
        reused, _ = inc.cache_plan(self.cache, self.fixture.state(), items, True)
        self.assertEqual(reused, {('single', ('Three.lean',)): reused[('single', ('Three.lean',))]})
        self.assertEqual(len(reused), 1)

    def test_previous_source_universe_cannot_be_truncated(self):
        receipt = json.loads((self.cache / 'receipt.json').read_text())
        receipt['source_universe'].pop('SquareIce/Independent.lean')
        (self.cache / 'receipt.json').write_text(json.dumps(receipt))
        self.assertEqual(self.plan()[0], {})

    def test_previous_group_key_cannot_be_mutated(self):
        receipt = json.loads((self.cache / 'receipt.json').read_text())
        receipt['execution_groups'][0]['names'] = ['One.lean']
        (self.cache / 'receipt.json').write_text(json.dumps(receipt))
        self.assertEqual(self.plan()[0], {})

    def test_bundle_fallback_is_requalified_not_reused(self):
        receipt = json.loads((self.cache / 'receipt.json').read_text())
        receipt['execution_groups'][0]['fallback'] = True
        (self.cache / 'receipt.json').write_text(json.dumps(receipt))
        reused, reasons = self.plan()
        self.assertEqual(len(reused), 1)
        self.assertIn(('single', ('Three.lean',)), reused)
        self.assertTrue(any('fallback must be requalified' in reason for reason in reasons))

    def test_no_reuse_flag_refreshes_without_reading_corrupt_cache(self):
        (self.cache / 'receipt.json').write_text('not json')
        reused, _ = inc.cache_plan(self.cache, self.fixture.state(), self.fixture.groups(), False)
        self.assertEqual(reused, {})

    def test_registry_list_edit_preserves_policy_but_logic_edit_invalidates(self):
        path = self.fixture.root / 'scripts/verify_square_ice_additions.py'
        original = path.read_text()
        digest = inc.registry_append_only_policy_hash(path)
        path.write_text(original.replace('Three.lean', 'Three.lean", "Four.lean'))
        self.assertEqual(inc.registry_append_only_policy_hash(path), digest)
        path.write_text(path.read_text() + '\nassert True\n')
        self.assertNotEqual(inc.registry_append_only_policy_hash(path), digest)

    def test_saved_receipt_explicitly_distinguishes_reuse(self):
        state = self.fixture.state()
        reused, _ = self.plan(state)
        results = {}
        for kind, _, names in self.fixture.groups():
            results[(kind, tuple(names))] = mock.Mock(outputs={name: OK.decode() for name in names})
        receipt = inc.save_receipt(self.cache, state, self.fixture.groups(), results, reused)
        self.assertEqual(receipt['fresh_count'], 0)
        self.assertEqual(receipt['reused_count'], 3)
        self.assertFalse(receipt['reused_count_is_elaboration_claim'])
        self.assertTrue(receipt['not_a_new_full_fresh_elaboration_when_reused'])


class AuditTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Fixture(Path(tmp.name) / 'repo').root
        self.work = self.root / 'work'
        self.work.mkdir()
        self.names = ['One.lean', 'Two.lean']

    def test_scan_preserves_lines_and_rejects_live_placeholders(self):
        path = self.root / 'SquareIce/C.lean'
        header = ('/- block /- sorry -/ axiom -/\n'
                  'def s := "unsafe \\" admit" -- sorry\n')
        path.write_text(header)
        self.assertIn(path, batch.scan_sources(self.root))
        for code in ['axiom a : Prop', 'theorem t : True := by sorry',
                     'example : True := by admit', 'private unsafe def a := 0']:
            with self.subTest(code=code):
                path.write_text(header + code)
                with self.assertRaisesRegex(SystemExit, 'C.lean:3:'):
                    batch.scan_sources(self.root)

    def test_custom_declarations_remain_independent(self):
        path = batch.audit_path(self.names[1], self.root)
        path.write_text(path.read_text() + 'example : True := by trivial\n')
        plan = batch.prepare_audits(self.root, self.names, 32, self.work)
        self.assertEqual([item[0] for item in plan.items], ['bundle', 'single'])
        self.assertEqual((plan.grouped, plan.singles), (1, 1))

    def test_audit_results_and_replay(self):
        plan = batch.prepare_audits(self.root, self.names, 32, self.work)
        text = (self.work / 'bundle-0000.lean').read_text()
        marks = re.findall(r'"(SQUAREICE_AUDIT_BOUNDARY_\w+)"', text)
        self.assertEqual(len(marks), 4)
        output = '\n'.join([marks[0], 'one', marks[1], marks[2], 'two', marks[3], ''])
        with mock.patch.object(batch, 'invoke', return_value=(0, output)):
            result = plan.run(plan.items[0])
        self.assertEqual(result.outputs, {'One.lean': 'one\n', 'Two.lean': 'two\n'})
        self.assertFalse(result.fallback)
        for invalid in [(1, ''), (0, output + marks[0] + '\n'),
                        (0, output.replace(marks[2], 'unexpected\n' + marks[2])),
                        (0, output.replace(marks[1], ''))]:
            with mock.patch.object(batch, 'invoke', side_effect=[
                    invalid, (0, 'first'), (1, 'second')]):
                replay = plan.run(plan.items[0])
            self.assertTrue(replay.fallback)
            self.assertEqual(replay.processes, 3)
            self.assertEqual(replay.returncode, 1)
            self.assertEqual(replay.outputs, {'One.lean': 'first', 'Two.lean': 'second'})

    def test_both_drivers_reject_placeholder_warnings_and_unapproved_axioms(self):
        for bad in ["declaration uses `sorry`", "declaration uses 'sorry'",
                    "depends on axioms: [propext,\n sorryAx]", "depends on axioms:\n[extra]"]:
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    batch.check_output(bad, "test")
                with self.assertRaises(ValueError):
                    inc.validate_output(bad.encode(), "test")
        self.assertEqual(batch.check_output(OK.decode(), "test"), 1)

    def test_duplicate_registry_names_rejected(self):
        path = self.root / 'scripts/verify_square_ice_additions.py'
        path.write_text('AUDITS = ["One.lean", "One.lean"]\n')
        with self.assertRaises(ValueError):
            batch.audit_names(path)


if __name__ == '__main__':
    unittest.main(verbosity=2)
