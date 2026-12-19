import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Real.Basic

/-!
# Lower-degree equations for a real plane variety

Source: https://mathoverflow.net/questions/486019/finding-lower-degree-h-with-mathrmvarf-mathrmvarg-cap-mathrmvar
(question by user551651, 2025-01-15; CC BY-SA 4.0). Credit: @lucasfreund2-cmd (original
formalization);
corrected statement: @TataSatyaPratheek.

Main question of the source: if `f, g ∈ ℝ[x, y]`, `deg f > deg g` and `V(f) ⊆ V(g)` in `ℝ²`,
must there be `h ∈ ℝ[x, y]` with `deg h < deg f` and `V(f) = V(g) ∩ V(h)`?

The variables indexed by `Fin 2` are the two real coordinates, `zeroSet` is the ordinary real
zero locus, and degrees are total degrees.

What was corrected. The previous statement had no condition on `g`, so `g = 0` (with
`V(g) = ℝ²`) was allowed, and the merged disproof used exactly `f = x`, `g = 0`. The
open-review entry of 2026-11-30 flagged this: "the disproof takes g = 0, whose totalDegree 0
is below deg f = 1 and whose zero set is ℝ², so no constant h works [...] A degenerate case
[...] the statement should require g ≠ 0." Review report #111271 (@jswiergo, confirmed by
@tox5tox5 and @jwiedeman) proposed the same fix. The question is about genuine polynomials `g`
(every example in the post has `g ≠ 0`), so the hypothesis `g ≠ 0` is added below. Matt F.'s
answer on the source page (2025-03-10) answers the question negatively for nonzero `g` with an
explicit sextic `f` and quintic `g`.
-/

namespace OMA.S_mo_486019

def zeroSet (p : MvPolynomial (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  {v | MvPolynomial.eval v p = 0}

theorem main : ∀ f g : MvPolynomial (Fin 2) ℝ, g ≠ 0 →
    g.totalDegree < f.totalDegree → zeroSet f ⊆ zeroSet g →
      ∃ h : MvPolynomial (Fin 2) ℝ, h.totalDegree < f.totalDegree ∧
        zeroSet f = zeroSet g ∩ zeroSet h := by
  sorry

end OMA.S_mo_486019
