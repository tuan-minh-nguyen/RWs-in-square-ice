# SMX7EUZF9 m1 integration — ordinary Jordan face connectivity

Parent: `0d346666d94b1e060910c248346d00950facde2a`, independently from other
active wide workers. O4 is untouched.

## Exact bounded mathematics

`Analysis/O2NativeCelwideJordanFaceConnectivity` constructs actual computable
`ComponentFacePath`s using only ordinary `Adjacent` steps, with recursively
listed carriers.

For a signed agreement circuit `C`:

* `exists_componentFacePath_jordanInside` connects any two faces satisfying
  `JordanInside C`, retaining every visited face in that carrier.
* `exists_componentFacePath_jordanOutside` does the same for `JordanOutside C`.
* `exists_componentFacePath_jordanOutside_beyond_centeredFaceBox` produces an
  exterior endpoint outside every given centred box and an actual path to it.

`JordanInside` is bounded Jordan interior **or circuit support**;
`JordanOutside` is exclusion from the bounded interior. Boundary vertices can
therefore occur on both carriers. Retaining those even vertices is essential:
deleting them would disconnect the ordinary face lattice even for thin planar
rectangles. This is the source-required carrier, not a concealed weakening.

The proof joins each circuit diagonal through two-step odd side-cell bridges,
uses winding separation to reroute arbitrary paths at the first circuit hit,
and completes exterior-to-infinity with an east ray from a rightmost circuit
vertex. No continuous-path-only or localization/probability premise is added.

This discharges the discrete connectivity obstruction identified by the first
localization attempt. It does not itself derive the final potential
disambiguation, inner Fill inclusion, shell second moment, `celwide.variance`,
QIP or main theorem. Those remain consumers of this bridge.

## Reproduction and integrated checks

`SMX7EUZF9_M1_COORDINATOR_REPLAY.log` independently reruns the member script:
exit 0 in 11.04 s, fresh full-SquareIce source/client/audit, forbidden scans
clean. The dynamic inventory is **63 entries**, 34 public/generated, 29 private
and one metadata-only artifact. Only `propext`, `Classical.choice` and
`Quot.sound` occur.

At integration, `import SquareIce` was replaced by explicit dependencies to
avoid a cycle; no statement or proof was weakened. The root
`BUILD_SMX7EUZF9_M1_TARGETED.log` freshly elaborates source, client and
umbrella: **2,228 modules**, three fresh elaborations, exit 0 in 10.33 s and
7,538,604 KiB peak RSS with dependency-aware caches.

`verification/run-SMX7EUZF9-m1-targeted.log` passes **1 of 1,371 unique
registered audits**, scans all **2,228 sources**, and confirms the same
63-entry inventory with only the permitted axioms. This is a targeted
cache-assisted check, not a new full registry or hosted CI.
