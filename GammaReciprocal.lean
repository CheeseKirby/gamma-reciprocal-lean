import GammaAssembly

/-!
# Gamma at reciprocal integers via a finite chain of beta integrals

The weight construction uses Exponential/CM/Classify.lean and the
cyclotomic calculation follows Exponential/Fields/EPSpecial.lean in
openai/math (0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
The argument does not invoke GammaLabels.assembled or CMTheory.assembled.
-/

namespace GammaReciprocal

open Complex Finset

theorem beta_chain_aux (z : ℂ) (hz : 0 < z.re) (k : ℕ) (hk : 1 ≤ k) :
    Gamma (k * z) * (∏ j ∈ Ico 1 k, betaIntegral z (j * z)) = Gamma z ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hkz : 0 < ((k : ℂ) * z).re := by
      simp only [Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero]
      exact mul_pos (by exact_mod_cast (show 0 < k by omega)) hz
    rw [Finset.prod_Ico_succ_top hk, Nat.cast_succ, add_mul, one_mul, add_comm,
      ← mul_assoc, mul_right_comm, ← Gamma_mul_Gamma_eq_betaIntegral hz hkz,
      mul_assoc, ih, pow_succ']

theorem beta_chain (n : ℕ) (hn : 2 ≤ n) :
    (∏ j ∈ Ico 1 n, betaIntegral (1 / n) (j / (n : ℂ))) = Gamma (1 / (n : ℂ)) ^ n := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hpos : 0 < (1 / (n : ℂ)).re := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_div, ofReal_re]
    positivity
  have h := beta_chain_aux _ hpos n (by omega)
  simpa only [mul_one_div, div_self hne, Gamma_one, one_mul] using h


open scoped Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Transcendental.transcendental_gamma_one_div.R1.lean (via LTS Wiki)
-- @Cameron-Lyons. We use only the algebraicity and positivity of the sine.
theorem isAlgebraic_sin_pi_div (n : ℕ) : IsAlgebraic ℚ (Real.sin (Real.pi / n)) := by
  let q : ℚ := (n : ℚ)⁻¹
  obtain ⟨p, hp_ne, hp_root⟩ := Real.isAlgebraic_sin_rat_mul_pi q
  have hq : IsAlgebraic ℚ (Real.sin ((q : ℝ) * Real.pi)) :=
    ⟨p.map (algebraMap ℤ ℚ),
      (Polynomial.map_ne_zero_iff
        (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)).mpr hp_ne,
      by rw [Polynomial.aeval_map_algebraMap, hp_root]⟩
  have heq : (q : ℝ) * Real.pi = Real.pi / n := by
    simp only [q, Rat.cast_inv, Rat.cast_natCast]
    ring
  rwa [heq] at hq

theorem sin_pi_div_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.sin (Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
    (div_lt_self Real.pi_pos hn_gt1)


theorem beta_endpoint (n : ℕ) (hn : 2 ≤ n) :
    betaIntegral (1 / n) (((n - 1 : ℕ) : ℂ) / n) = (π : ℂ) / sin (π / n) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hx : 0 < (1 / (n : ℂ)).re := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_div, ofReal_re]
    positivity
  have hy : 0 < (((n - 1 : ℕ) : ℂ) / n).re := by
    rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_div, ofReal_re]
    have : 0 < n - 1 := by omega
    positivity
  have he : ((n - 1 : ℕ) : ℂ) / n = 1 - 1 / (n : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_div, div_self hn0]
  rw [betaIntegral_eq_Gamma_mul_div _ _ hx hy, he,
    show (1 / (n : ℂ)) + (1 - 1 / n) = 1 by ring, Gamma_one, div_one]
  rw [Gamma_mul_Gamma_one_sub, mul_one_div]

noncomputable def properProduct (n : ℕ) : ℂ :=
  ∏ j ∈ Ico 1 (n - 1), betaIntegral (1 / n) (j / (n : ℂ))

theorem complete_product (n : ℕ) (hn : 2 ≤ n) :
    properProduct n * (π : ℂ) =
    Gamma (1 / (n : ℂ)) ^ n * sin (π / n) := by
  have hs : sin (π / (n : ℂ)) ≠ 0 := by
    rw [← ofReal_natCast, ← ofReal_div, ← ofReal_sin]
    exact ofReal_ne_zero.mpr (sin_pi_div_pos hn).ne'
  have h := beta_chain n hn
  have hr : Ico 1 n = Ico 1 (n - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [hr, Finset.prod_Ico_succ_top (by omega : 1 ≤ n - 1), beta_endpoint n hn,
      ← mul_div_assoc] at h
  exact (div_eq_iff hs).mp h

theorem product_ne (n : ℕ) (hn : 2 ≤ n) : properProduct n * (π : ℂ) ≠ 0 := by
  rw [complete_product n hn]
  have hx : 0 < (1 / (n : ℂ)).re := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_div, ofReal_re]
    positivity
  refine mul_ne_zero (pow_ne_zero _ (Gamma_ne_zero_of_re_pos hx)) ?_
  rw [← ofReal_natCast, ← ofReal_div, ← ofReal_sin]
  exact ofReal_ne_zero.mpr (sin_pi_div_pos hn).ne'

theorem product_alg (n : ℕ) (hn : 2 ≤ n)
    (h : IsAlgebraic ℚ (Real.Gamma (1 / (n : ℝ)))) :
    IsAlgebraic ℚ (properProduct n * (π : ℂ)) := by
  rw [complete_product n hn, ← ofReal_natCast, ← ofReal_one, ← ofReal_div,
    Gamma_ofReal, ← ofReal_div, ← ofReal_sin]
  have hg : IsAlgebraic ℚ ((Real.Gamma (1 / (n : ℝ)) : ℝ) : ℂ) := h.algebraMap
  exact (hg.pow n).mul (isAlgebraic_sin_pi_div n).algebraMap

theorem inverse_pi_factor (n : ℕ) (hn : 2 ≤ n)
    (h : IsAlgebraic ℚ (Real.Gamma (1 / (n : ℝ)))) :
    ∃ c : algebraicClosure ℚ ℂ, (π : ℂ)⁻¹ = c * properProduct n := by
  have hq := mem_algebraicClosure_iff.mpr (product_alg n hn h)
  refine ⟨⟨_, inv_mem hq⟩, ?_⟩
  change (π : ℂ)⁻¹ = (properProduct n * (π : ℂ))⁻¹ * properProduct n
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (left_ne_zero_of_mul (product_ne n hn)), mul_one]


/-- It suffices to construct a weight for products of proper beta integrals. -/
structure PeriodWeight where
  w : ℂ → ℚ
  mul {x y : ℂ} : x ≠ 0 → y ≠ 0 → w (x * y) = w x + w y
  alg {z : ℂ} : IsAlgebraic ℚ z → w z = 0
  pi : w (π : ℂ) = 1
  beta (x y : ℚ) : 0 < x → 0 < y → x + y < 1 → w (betaIntegral x y) = 0

theorem PeriodWeight.on_product (W : PeriodWeight) (s : Finset ℕ) (f : ℕ → ℂ)
    (hne : (∏ j ∈ s, f j) ≠ 0) (hw : ∀ j ∈ s, W.w (f j) = 0) :
    W.w (∏ j ∈ s, f j) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact W.alg isAlgebraic_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hne ⊢
    have hz := right_ne_zero_of_mul hne
    rw [W.mul (left_ne_zero_of_mul hne) hz, hw a (mem_insert_self ..),
      ih hz (fun j hj => hw j (mem_insert_of_mem hj)), add_zero]

theorem PeriodWeight.on_complete (W : PeriodWeight) (n : ℕ) (hn : 2 ≤ n) :
    W.w (properProduct n * (π : ℂ)) = 1 := by
  have hz := product_ne n hn
  rw [W.mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz), W.pi,
    add_eq_right]
  apply W.on_product _ _ (left_ne_zero_of_mul hz)
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
  have hx : 0 < 1 / (n : ℚ) := by positivity
  have hy : 0 < j / (n : ℚ) := by positivity
  have hxy : 1 / (n : ℚ) + j / (n : ℚ) < 1 := by
    rw [← add_div, div_lt_one (by positivity : (0 : ℚ) < n)]
    exact_mod_cast (show 1 + j < n by omega)
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using W.beta _ _ hx hy hxy

theorem PeriodWeight.gamma (W : PeriodWeight) (n : ℕ) (hn : 2 ≤ n) :
    Transcendental ℚ (Real.Gamma (1 / (n : ℝ))) := by
  intro h
  exact zero_ne_one ((W.alg (product_alg n hn h)).symm.trans (W.on_complete n hn))


open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Exponential

abbrev GammaGal := qbar ≃ₐ[ℚ] qbar

open scoped ComplexConjugate

noncomputable def GammaGal.conj : GammaGal :=
  (Complex.conjAe.restrictScalars ℚ).restrictNormal qbar

theorem GammaGal.coe_conj (x : qbar) : (GammaGal.conj x : ℂ) = conj (x : ℂ) :=
  (Complex.conjAe.restrictScalars ℚ).restrictNormal_commutes qbar x

def Cyc (g : GammaGal) (x y : ℚ) : Prop :=
  y ∈ Set.Ico 0 1 ∧ ∃ z : qbar, (z : ℂ) = exp (2 * π * I * x) ∧
    (g z : ℂ) = exp (2 * π * I * y)

theorem cyc_conj {x : ℚ} (hx : 0 < x) (hx' : x < 1) : Cyc GammaGal.conj x (1 - x) := by
  have h : exp (2 * π * I * x) ∈ qbar := by
    rw [mul_comm _ (x : ℂ), ← Rat.smul_def]
    exact (mem_logSpace _).mp (logSpace.smul_mem x two_pi_I_mem_logSpace)
  refine ⟨⟨by linarith, by linarith⟩, ⟨_, h⟩, rfl, ?_⟩
  rw [GammaGal.coe_conj]
  change conj (exp (2 * π * I * x)) = _
  rw [← exp_conj, Rat.cast_sub, Rat.cast_one, mul_sub, mul_one, exp_sub, exp_two_pi_mul_I,
    one_div, ← exp_neg]
  simp [map_ofNat]

theorem tate_eq_pi : mclass (2 * π * I) = mclass π := by
  have hI : I ∈ qbar := by
    suffices I ^ 2 ∈ qbar from IsIntegral.of_pow (n := 2) (by decide) this
    rw [I_sq]
    exact neg_mem (one_mem _)
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [mclass_mul (mul_ne_zero (by norm_num) hp) I_ne_zero, mclass_mul (by norm_num) hp,
    mclass_eq_zero.mpr hI, mclass_eq_zero.mpr (show (2 : ℂ) ∈ qbar from ofNat_mem ..),
    zero_add, add_zero]

noncomputable def weightOfLabel
    (L : MClass →ₗ[ℚ] (GammaGal → ℚ))
    (ht : L (mclass (2 * π * I)) = 1)
    (hs : ∀ x y : ℚ, 0 < x → 0 < y → x + y < 1 →
      ∀ g u v, Cyc g x u → Cyc g y v →
      L (mclass (betaIntegral x y)) g = if u + v < 1 then 1 else 0) :
    PeriodWeight where
  w z := L (mclass z) GammaGal.conj
  mul hx hy := by rw [mclass_mul hx hy, map_add]; rfl
  alg hz := by
    rw [mclass_eq_zero.mpr (mem_algebraicClosure_iff.mpr hz), map_zero]
    rfl
  pi := by
    rw [tate_eq_pi] at ht
    exact congrFun ht GammaGal.conj
  beta x y hx hy hxy := by
    rw [hs x y hx hy hxy _ _ _ (cyc_conj hx (by linarith)) (cyc_conj hy (by linarith)),
      ite_eq_right (by linarith : ¬ 1 - x + (1 - y) < 1)]


/-- We only need existence of a label. No injectivity or conjugation
theorem about the entire space of CM periods is required. -/
theorem exists_period_weight : Nonempty PeriodWeight := by
  let _ : CMFacts := CMFacts.assembled
  obtain ⟨v, hv⟩ := CMRelations.assembled
  have hker : ∀ G l, (l, 0) ∈ v.graphAt G → l = 0 := by
    intro G l h
    obtain ⟨_, _, _, _, _, hp, ho⟩ := GiantObstruction.assembled.realizes hv G
    exact hp.zero_snd ho.eq_one_of_class h
  obtain ⟨L, hL, _⟩ := hv.exists_label hker
  refine ⟨weightOfLabel L hL.tate ?_⟩
  intro x y hx hy hxy g u w hu hw
  exact (EP.BetaPeriod.assembled x y hx hy hxy).2 L hL g u w hu hw

theorem transcendental_gamma_one_div (n : ℕ) (hn : 2 ≤ n) :
    Transcendental ℚ (Real.Gamma (1 / (n : ℝ))) := by
  obtain ⟨W⟩ := exists_period_weight
  exact W.gamma n hn

end GammaReciprocal
