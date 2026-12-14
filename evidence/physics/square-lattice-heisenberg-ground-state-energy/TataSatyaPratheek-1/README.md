# Square-lattice spin-1/2 Heisenberg energy: a 4×8 reflected region

[Left to Solve problem](https://lefttosolve.com/physics/p/square-lattice-heisenberg-ground-state-energy)

With exchange one and two bonds per site, `run.py` certifies

**e₀ ≥ −0.675161558 (printed: −337580779/500000000)**, claimed as e₀ ∈ [−0.675162, −1/2].

The upper end is the elementary Néel bound −1/2. This submission is about the lower end only. The best open lower claims before this pull request were −0.675637 (#287251, Ajaypal260), −0.67574116 (#285614, Nyovelt) and −0.6757537 (#277352, mrcoven94). An earlier version of this pull request used a 3×6 reflected region and certified −0.675234; this version enlarges the region to 4×8 sites, about 7.2·10⁻⁵ better, and about 4.8·10⁻⁴ over #287251.

Run `python3 -I run.py` with Python 3.12 and NumPy 2.2.6. Locally it takes about 6 s and 0.6 GB on one core. The file is 487 KB. The only stdout line is the interval. Diagnostics, including the exact integers A, B and S, go to stderr.

## What is reused, and what is new

This builds on #287251, which builds on #285614 and #277352. All three are Apache-2.0 contributions to this repository. The following parts of `run.py` are copied from #287251 without change:

- the moment algebra: `polynomials`, `pairings`, `expand`, `product_table`, `matching_key`;
- the word lists `basis` and the square-symmetry sectors `sectors`;
- the 320 stationarity identities `stationarity`;
- the sparse map `coefficients` / `make_map`;
- the exact evaluation `exact_totals`.

The mathematical justification of those parts is in the READMEs of #277352 and #287251, and it applies here verbatim. I summarise it only where the argument changes.

Two things are new:

1. **The reflected region.** #287251 introduced reflection-positivity forms ⟨A θA⟩ ≥ 0 for words A on columns 9–10 and rows 9–12 of the 22×22 patch (8 sites), mirrored to columns 11–12. The earlier version of this pull request used columns 8–10 and rows 8–13. Here the region is columns 7–10 and rows 7–14 (32 sites, `REGION = (7, 7, 14)`). The same mirror line lies between columns 10 and 11, and the same word lists, parity split and sign 4·(−1)^degree are used. The five reflection blocks grow from dimensions 28, 116, 29, 36, 24 (#287251) and 144, 294, 145, 92, 77 (earlier 3×6 version) to **276, 308, 277, 92, 77**. The growth is limited by the word lists of `basis` themselves: triples need radius² ≤ 40 about the patch centre, pairs squared length ≤ 20. The old blocks are contained in the new ones (every word of the old region is a word of the new region), so they are dropped. No new moment keys appear: the 42,820 keys are the same as in #287251.
2. **A new joint witness.** All fifteen Gram factors and the 320 stationarity multipliers were re-optimised together. The optimum moves, so no factor of #287251 is reused.

`pencils()` is the only changed function: its region test now reads `x0 <= i // w < 11 and y0 <= i % w <= y1`. `read_seed` decodes the new payload. The in-run floating polish of #287251 is removed, since the stored factors are already polished. The program therefore evaluates exactly what it stores.

## Why the reflection forms are valid on the larger region

Take L a multiple of 8 and at least 128. The torus Hamiltonian is reflection positive for the reflection through the bond-centred line between columns 10 and 11 (and its antipodal seam). The map θ reflects sites, complex-conjugates scalars and sends each Pauli matrix to minus its mirror image. #287251 gives the argument: the two crossing terms of −H are sums of (P/2)·θ(P/2), the cone of sums of D·θD is closed under products, and the Lie–Trotter formula then puts e^{−βH} in that cone. Hence ⟨A θA⟩ ≥ 0 in the Gibbs state, and therefore in the normalized ground projector, for every A supported on the left half.

Nothing in the argument depends on the size of the support of A, only on its being in the left half (x ≤ 10 in patch coordinates, which is half of the torus once the patch is embedded). The region x ∈ {7, …, 10}, y ∈ {7, …, 14} is inside the left half and inside the patch. Its mirror x ∈ {11, …, 14} is inside the patch too. A real combination of left words gives a real quadratic form in the Gram coefficients. The word phases and the factor (−1)^degree are exactly those of #287251. The extra factor 4 is a positive normalisation.

## Exact arithmetic and error analysis

The witness consists of integer factor matrices Z_k (one per block) and integer stationarity weights on the grid 2⁻⁸⁸. The factor entries lie on the grid 2⁻⁴⁴, and are stored as 28-bit integers times one common power of two, to keep the file under 500 KB.

- Each stored entry is a signed integer below 2³¹ times a power of two, decoded from four bit planes.
- `exact_totals` converts every factor to Python integers. The conversion is exact: data·2^k/2⁴⁴·2⁴⁴ is an exactly representable double, and it is checked below 2⁴⁴ in modulus.
- It then forms Z_kᵀZ_k in Python integers and multiplies by the integer coefficients of the sparse map in object arrays, with a type check.

For each block, Z_kᵀZ_k is positive semidefinite by construction. So the sum of all forms, plus the stationarity combination (which is zero), is a nonnegative linear combination of moments:

$$0 \le A + B\,c + \sum_M a_M \langle M\rangle \le A + B\,c + S,\qquad S=\sum_M |a_M|,$$

because every remaining matching moment has modulus at most one. With c = ⟨Z₀Z₁⟩ and e₀ = 3c/2 this gives e₀ ≥ −3(A+S)/(2B), after checking B > 0. No floating-point residual, tolerance or eigenvalue test enters the bound. Floating-point arithmetic only proposes the integers.

The local run gives:

- A = 269745270167998752406634496
- B = 599297709509504774801719296
- S = 3246390256435378257920

The residual S costs 3S/(2B) ≈ 8.1·10⁻⁶ in energy, and −3(A+S)/(2B) = −0.67516155… The printed endpoint is that rational rounded down to a multiple of 10⁻⁹. The decoded integers are platform independent, because they are read from the payload and never recomputed in floating point. The printed rational is therefore the same on every machine.

The bound is thermodynamic. Every constraint holds for the ground projector of every torus with L ≡ 0 (mod 8), L ≥ 128. Hence it bounds E₀(L)/L² for all those L, and by existence of the limit it bounds e₀. No finite-torus value or extrapolation is used.

## How the witness was found (not part of the proof)

1. I built the same sparse map with the larger region.
2. I solved the resulting SDP with SCS 3.3.2, in the form: minimise A + Σ|residual| subject to B = 1. The run was warm-started from the ordinary-form factors of the earlier 3×6 version and from least-squares moments obtained from their complementary slackness. Primal and dual objectives agreed to about 10⁻⁶, near −0.675087.
3. I factored the PSD blocks by eigendecomposition.
4. I removed the equality residual by Gauss–Newton steps on the factors, each step a minimum-norm LSQR solve. Together with rounding to the 28-bit grid, this costs about 7.5·10⁻⁵ against the SCS value.

None of these steps is trusted by the verifier.

I also tested ground-state ("energy-optimality") forms ⟨B†[H,B]⟩ ≥ 0 on sub-patches. On small patches they help a lot. Next to the 22×22 Gram blocks they were not active (the matrices were strictly positive at the optimal moments), so they are not used here.

Tools: Claude Code (Claude Opus 5.5) wrote the search and the verifier changes. Offline only: Python 3.12, NumPy 2.2.6, SciPy 1.18.1, SCS 3.3.2.
