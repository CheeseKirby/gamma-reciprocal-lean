import QuarterConsequences
import EarlierProof

/-! Check both proofs against the same statement, then audit the axioms. -/

example (n : ℕ) (hn : 2 ≤ n) : Transcendental ℚ (Real.Gamma (1 / (n : ℝ))) :=
  GammaReciprocal.transcendental_gamma_one_div n hn

example (n : ℕ) (hn : 2 ≤ n) : Transcendental ℚ (Real.Gamma (1 / (n : ℝ))) :=
  GammaOneDiv.transcendental_gamma_one_div n hn

#print axioms GammaReciprocal.transcendental_gamma_one_div
#print axioms GammaOneDiv.transcendental_gamma_one_div
#print axioms QuarterGamma.proper_eq_quarter
#print axioms QuarterGamma.separation
#print axioms QuarterGamma.target
#print axioms GammaSquare.rational_gamma
#print axioms GammaSquare.gamma_products
#print axioms GammaSquare.no_inverse_pi
