import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-!
# When can `x₁² + ⋯ + x_d² - c` divide a linear polynomial over `𝔽_p`?

Source: https://mathoverflow.net/questions/345716/can-a-quadratic-polynomial-in-mathbbf-px-1-dots-x-d-divide-a-linea
Question by Wenbo Sun, 2019-11-10 (CC BY-SA 4.0).
Credit: @etaubman (original formalization and the definitions `quadratic`, `linear`);
corrected statement: @TataSatyaPratheek.

The question: let `2 ≤ d ≪ p` with `p` prime, and let
`M = x₁² + ⋯ + x_d² - c` and `L = a₁x₁ + ⋯ + a_dx_d + a₀` be nontrivial polynomials in
`𝔽_p[x₁, …, x_d]`. Is it possible that `M ∣ L`, in the question's sense that
`M(x) = 0 → L(x) = 0` for all `x ∈ 𝔽_p^d`?

The asker's Remark 2 derives a negative answer for `d ≥ 3` from exponential sums, and
Fedor Petrov's comment answers "No" for `p > 3`: `M` is invariant under changing the sign
of one coordinate while `L` is not, so it suffices to find a zero of `M` whose `i`-th
coordinate is nonzero, where `a_i ≠ 0`.

What was corrected. The previous statement only asserted that the divisibility is possible
for `d = 2`, `c = 0` and infinitely many `p ≡ 3 (mod 4)` (where `x₁² + x₂² = 0` has only the
trivial zero). The open-review entry of 2026-11-28 (PR 27688) flagged it: "The formal
'possible' answer uses only the degenerate case d=2, c=0, p=3 mod 4 [...] not the question's
intended content. The statement also hard-codes d=2." The statement below answers the
question for every `d ≥ 2`, every `c` and every odd prime `p` (so `d ≪ p` is not needed,
only `p ≠ 2`, which `2 ≤ d ≪ p` presupposes): the divisibility occurs for some nontrivial
`L` exactly in that corner case `d = 2`, `c = 0`, `p ≡ 3 (mod 4)`. Thus it records both
Fedor Petrov's "No" and the exception.

`M` itself is never the zero polynomial (its `x₁²` coefficient is `1`), so its
nontriviality is automatic. `L` is nontrivial when it is not the zero polynomial; this
includes nonzero constants `L = a₀`, for which `M ∣ L` would mean that `M` has no zero.
-/

namespace OMA.S_mo_345716

open MvPolynomial

/-- `M = x₁² + ⋯ + x_d² - c`. -/
noncomputable def quadratic (p d : ℕ) (c : ZMod p) : MvPolynomial (Fin d) (ZMod p) :=
  (∑ i, X i ^ 2) - C c

/-- `L = a₁x₁ + ⋯ + a_dx_d + a₀`. -/
noncomputable def linear (p d : ℕ) (a : Fin d → ZMod p) (a₀ : ZMod p) :
    MvPolynomial (Fin d) (ZMod p) :=
  (∑ i, C (a i) * X i) + C a₀

/-- The question's divisibility `M ∣ L`: every zero of `M` in `𝔽_p^d` is a zero of `L`. -/
def Divides (p d : ℕ) (c : ZMod p) (a : Fin d → ZMod p) (a₀ : ZMod p) : Prop :=
  ∀ x : Fin d → ZMod p, eval x (quadratic p d c) = 0 → eval x (linear p d a a₀) = 0

/-- For an odd prime `p`, `d ≥ 2` and `c ∈ 𝔽_p`, some nontrivial `L` is divisible by
`M = x₁² + ⋯ + x_d² - c` in the question's sense if and only if `d = 2`, `c = 0` and
`p ≡ 3 (mod 4)`. -/
theorem main : ∀ (p d : ℕ) (c : ZMod p), p.Prime → p ≠ 2 → 2 ≤ d →
    ((∃ (a : Fin d → ZMod p) (a₀ : ZMod p), linear p d a a₀ ≠ 0 ∧ Divides p d c a a₀) ↔
      (d = 2 ∧ c = 0 ∧ p % 4 = 3)) := by
  sorry

end OMA.S_mo_345716
