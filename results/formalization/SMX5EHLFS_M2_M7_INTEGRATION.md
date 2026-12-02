# SMX5EHLFS m2/m7 integration

## m2 actual band current

For every stream band, the Riesz/forward-gradient construction gives two L2
current components with divergence form and squared-norm bound
`(4*sqrt 2*bandFaceL4*||u||)^2`, using the three literal increments. The
relative omitted-residual keeps outer residual and scalar band forcing at the
same inner trial. The tiled-axis qequ assembly adds that current to the literal
residual with factor -2 intact.

Still open: regularized-band summation, Cauchy/L2 limit, c second-moment rate,
actual scale sequence and qtail. Hashes: source
`309e0768349e585c7a7ba939e03bc8cfa8276056ed9846cd217849ccc7294f50`; audit
`0eece1b1e8d41048ab35c95a795017fe06a208fed11354cca5fbe940df5bb4fd`.

## m7 changing-cutoff initial energy

The exact unrestricted increment splits into the protected quadratic shear and
the exceptional signed response on one coherent law, with finite-range
integrability. The upper bound retains
`4*nu⁻¹*||fst P||²*(oddDF 1*Cs*bandJ(2^M,2^N))` and
`sqrt(4*C)*s*sqrt 2*(r/R)^(beta/2)`. No good-event probability or contraction
factor is assumed. celstart's old-response evaluation, log s and actual scale
choices remain open.

Source hash: `fdf01f608921a2caab053042a137f645d6bbbeabb474d8b93aa66f6b89562f45`.
Main audit hash: `7a0907e5553214b2ce1f7655eed945b7619fd37986c59e215cc273ed730fac0c`.

## Unit-client repair

The anonymous client example built but produced no module declaration. It was
renamed, without changing its statement or proof, to
`unitCell_cumulativeNativeCoarseResponse_sub_le_half` and now has one dynamic
full-signature/axiom audit. Earlier comment/counter syntax and environment
errors are preserved in `BUILD_SMX5EHLFS_M2_M7.log` and
`O123_SMX5EHLFS_M2_M7_TARGETED.log`; the final repaired logs are
`BUILD_SMX5EHLFS_M2_M7_AUDIT_REPAIR.log` and
`O123_SMX5EHLFS_M2_M7_AUDIT_REPAIR_TARGETED.log`.

Client source hash: `6e50d7655e723aa08bf8f2b99534e89547f0a2687f1688ec4631f5ca00018d93`.
Client audit hash: `3f1dec07df00b46dd3672a54376d9874dcaa9c79199b8a5e073b008c6da66826`.

Canonical integration passes with 1962 modules and 1231 registered audits.
Only propext, Classical.choice and Quot.sound occur. No global O2/O3 or QIP
completion is claimed.
