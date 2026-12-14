import GammaAssembly
import OAI.NumberTheory.Transcendence.Exponential.CM.Conjugation
import OAI.NumberTheory.Transcendence.Exponential.Fields.EPSpecial

/-!
# Specialization of the published Gamma-label theorem

The following three assembly declarations come from OpenAI, openai/math,
commit 0a7d702ba75db81ba09de7600adeefcd637588c1, under Apache-2.0.
Source: lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialIndependence.lean.
The final argument specializes the result to reciprocal integers.
-/

theorem OAI.NumberTheory.Transcendence.Exponential.CMConjugation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.CMConjugation :=
  @OAI.NumberTheory.Transcendence.Exponential.CMConjugation.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.HomTheory.assembled)
    (@OAI.NumberTheory.Transcendence.UVETheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.PairTheory.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.CMTheory.assembled :
    OAI.NumberTheory.Transcendence.Exponential.CMTheory :=
  @OAI.NumberTheory.Transcendence.Exponential.CMTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.CMFacts.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.CMRelations.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.GiantObstruction.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.CMConjugation.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.GammaLabels.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.GammaLabels :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.GammaLabels.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.CMTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.EP.BetaPeriod.assembled)

open OAI.NumberTheory.Transcendence.Exponential

theorem GammaOneDiv.of_rational_gamma
    (H : ∀ x : ℚ, (¬ ∃ z : ℤ, x = z) → Complex.Gamma x ∉ algebraicClosure ℚ ℂ) :
    ∀ n : ℕ, 2 ≤ n → Transcendental ℚ (Real.Gamma (1 / (n : ℝ))) := by
  intro n hn h
  have hn' : (1 : ℚ) < n := by exact_mod_cast (show 1 < n by omega)
  have h0 : (0 : ℚ) < 1 / n := by positivity
  have h1 : (1 : ℚ) / n < 1 := (div_lt_one (by positivity)).2 hn'
  have hx : ¬ ∃ z : ℤ, (1 : ℚ) / n = z := by
    rintro ⟨z, hz⟩
    rw [hz] at h0 h1
    have hz0 : 0 < z := by exact_mod_cast h0
    have hz1 : z < 1 := by exact_mod_cast h1
    omega
  apply H _ hx
  rw [show ((1 / (n : ℚ) : ℚ) : ℂ) = ((1 / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, mem_algebraicClosure_iff]
  exact h.algebraMap

theorem GammaOneDiv.transcendental_gamma_one_div :
    ∀ n : ℕ, 2 ≤ n → Transcendental ℚ (Real.Gamma (1 / (n : ℝ))) := by
  apply GammaOneDiv.of_rational_gamma
  intro x hx h
  exact (EP.GammaLabels.assembled.gamma x hx).2.1 (mclass_eq_zero.mpr h)
