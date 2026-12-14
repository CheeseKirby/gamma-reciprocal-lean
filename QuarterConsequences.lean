import GammaReciprocal

/-!
# Diagonal beta values up to a quarter

The span identity and weight equivalence are unconditional.
The final section supplies the separation using the period weight constructed in GammaReciprocal.

For the period-theoretic input see OpenAI, openai/math, commit
0a7d702ba75db81ba09de7600adeefcd637588c1, Exponential/Fields/EPSpecial.lean.
The standalone version uses the imported construction only in the last section.
-/

namespace QuarterGamma

open Complex Finset

-- Source: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence
-- Adapted from Basic.lean, Shared/Logs.lean and Exponential/MClass.lean (OpenAI).
noncomputable abbrev qbar : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

noncomputable def logSpace : Submodule ℚ ℂ where
  carrier := {z | exp z ∈ qbar}
  zero_mem' := show exp 0 ∈ qbar by rw [exp_zero]; exact qbar.one_mem
  add_mem' {x y} hx hy :=
    show exp (x + y) ∈ qbar by rw [exp_add]; exact qbar.mul_mem hx hy
  smul_mem' r z hz := by
    change IsIntegral ℚ (exp (r • z))
    apply IsIntegral.of_pow r.den_pos
    rw [← exp_nat_mul, Rat.smul_def, ← mul_assoc,
      show (r.den : ℂ) * r = (r.num : ℂ) by exact_mod_cast r.den_mul_eq_num]
    rw [exp_int_mul]
    exact zpow_mem (show exp z ∈ qbar from hz) _

@[simp] theorem mem_logSpace (z : ℂ) : z ∈ logSpace ↔ exp z ∈ qbar := Iff.rfl

/-- The rational vector space ℂˣ/qbarˣ. -/
noncomputable abbrev MClass := ℂ ⧸ logSpace

/-- Exponential composed with taking multiplicative class. -/
noncomputable def MClass.exp : ℂ →ₗ[ℚ] MClass := logSpace.mkQ

/-- Multiplicative class modulo nonzero algebraics. Extended to zero by value zero. -/
noncomputable def mclass (x : ℂ) : MClass := MClass.exp (Complex.log x)

variable {x y : ℂ}

/- ## The quotient homomorphism -/

@[simp] theorem mclass_zero : mclass 0 = 0 := by simp [mclass]

@[simp] theorem mclass_one : mclass 1 = 0 := by simp [mclass]

theorem MClass.exp_eq_zero : MClass.exp x = 0 ↔ Complex.exp x ∈ qbar :=
  Submodule.Quotient.mk_eq_zero logSpace

theorem mclass_exp (x : ℂ) : mclass (Complex.exp x) = MClass.exp x := by
  rw [mclass, ← sub_eq_zero, ← map_sub, MClass.exp_eq_zero, Complex.exp_sub,
    Complex.exp_log (Complex.exp_ne_zero x), div_self (Complex.exp_ne_zero x)]
  exact qbar.one_mem

theorem mclass_eq_zero : mclass x = 0 ↔ x ∈ qbar := by
  by_cases h : x = 0
  · simp [h]
  rw [mclass, MClass.exp_eq_zero, Complex.exp_log h]

theorem mclass_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    mclass (x * y) = mclass x + mclass y := by
  rw [← Complex.exp_log hx, ← Complex.exp_log hy, ← Complex.exp_add,
    mclass_exp, mclass_exp, mclass_exp, map_add]

@[simp] theorem mclass_inv (x : ℂ) : mclass x⁻¹ = - mclass x := by
  by_cases h : x = 0
  · simp [h]
  rw [eq_neg_iff_add_eq_zero, ← mclass_mul (inv_ne_zero h) h, inv_mul_cancel₀ h, mclass_one]

theorem mclass_div (hx : x ≠ 0) (hy : y ≠ 0) :
    mclass (x / y) = mclass x - mclass y := by
  rw [div_eq_mul_inv, mclass_mul hx (inv_ne_zero hy), mclass_inv, sub_eq_add_neg]

theorem mclass_eq_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    mclass x = mclass y ↔ x / y ∈ qbar := by
  rw [← mclass_eq_zero, mclass_div hx hy, sub_eq_zero]

theorem mclass_eq_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    mclass x = mclass y ↔ ∃ c : qbar, x = (c : ℂ) * y := by
  rw [mclass_eq_iff hx hy]
  exact ⟨fun h => ⟨⟨_, h⟩, (div_mul_cancel₀ _ hy).symm⟩,
    fun ⟨c, h⟩ => (div_eq_iff hy).mpr h ▸ c.2⟩

-- Adapted from OpenAI, Shared/Logs.lean and Exponential/Fields/Gamma.lean.
open scoped Real

theorem two_pi_I_mem_logSpace : (2 * Real.pi * I : ℂ) ∈ logSpace := by simp

theorem sin_pi_mul_rat_mem_qbar (x : ℚ) : sin (π * x) ∈ qbar := by
  have h : exp (π * x * I) ∈ qbar := by
    convert! (mem_logSpace _).mp (logSpace.smul_mem (x / 2) two_pi_I_mem_logSpace) using 2
    rw [Rat.smul_def]
    push_cast
    ring
  have hI : I ∈ qbar := by
    suffices I ^ 2 ∈ qbar from IsIntegral.of_pow (n := 2) (by decide) this
    rw [I_sq]
    exact neg_mem (one_mem _)
  rw [sin, neg_mul, exp_neg]
  exact qbar.div_mem (mul_mem (sub_mem (inv_mem h) h) hI) (ofNat_mem ..)

theorem Gamma_rat_reflection (x : ℚ) :
    ∃ c : qbar, Gamma x * Gamma (1 - x) = (c : ℂ) * π := by
  rw [Gamma_mul_Gamma_one_sub, div_eq_mul_inv, mul_comm]
  exact ⟨⟨_, inv_mem (sin_pi_mul_rat_mem_qbar _)⟩, rfl⟩

-- The reflection and addition identities are adapted from OpenAI,
-- Exponential/Fields/Gamma.lean at the revision cited above.

variable {x y : ℚ}

theorem rat_noninteger_iff : (¬ ∃ n : ℤ, x = n) ↔ Int.fract x ≠ 0 := by
  simpa using not_congr (Int.fract_eq_fract (a := x) (b := 0)).symm

theorem rat_fract_ne_zero (hx : x ∈ Set.Ioo 0 1) : Int.fract x ≠ 0 := by
  rw [Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩]
  exact hx.1.ne'

theorem Gamma_rat_ne_zero (hx : Int.fract x ≠ 0) : Gamma x ≠ 0 := by
  apply Gamma_ne_zero
  rintro n h
  exact rat_noninteger_iff.mpr hx ⟨-(n : ℤ), by exact_mod_cast h⟩

noncomputable def gammaClass (x : ℚ) := mclass (Gamma x)

theorem gammaClass_reflect (hx : x ∈ Set.Ioo 0 1) :
    gammaClass x + gammaClass (1 - x) = mclass π := by
  have hx' : 1 - x ∈ Set.Ioo 0 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := mul_ne_zero (Gamma_rat_ne_zero (rat_fract_ne_zero hx))
    (Gamma_rat_ne_zero (rat_fract_ne_zero hx'))
  rw [gammaClass, gammaClass, ← mclass_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
    mclass_eq_mul h (by exact_mod_cast Real.pi_ne_zero), Rat.cast_sub, Rat.cast_one]
  exact Gamma_rat_reflection x

theorem gammaClass_add (hx : 0 < x) (hy : 0 < y) :
    gammaClass x + gammaClass y = gammaClass (x + y) + mclass (betaIntegral x y) := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have hy' : 0 < (y : ℂ).re := by simpa using hy
  have h := mul_ne_zero (Gamma_ne_zero_of_re_pos hx') (Gamma_ne_zero_of_re_pos hy')
  simp only [gammaClass, Rat.cast_add]
  rw [← mclass_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  rw [Gamma_mul_Gamma_eq_betaIntegral hx' hy'] at h ⊢
  exact mclass_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)

/-- Reflection preserves the absolute error. Below the midpoint, doubling
multiplies that error by two. On a finite set this forces all errors to vanish. -/
theorem folded_doubling (n : ℕ) (f : ℕ → ℚ)
    (hr : ∀ k, 0 < k → k < n → f (n - k) = -f k)
    (hd : ∀ k, 0 < k → 2 * k < n → f (2 * k) = 2 * f k)
    (a : ℕ) (ha : 0 < a) (han : a < n) : f a = 0 := by
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image (Finset.Ico 1 n) (fun k => |f k|)
    ⟨a, Finset.mem_Ico.mpr ⟨ha, han⟩⟩
  obtain ⟨hk1,hkn⟩ := Finset.mem_Ico.mp hk
  have small (b : ℕ) (hb : 0 < b) (hb' : 2 * b < n) : 2 * |f b| ≤ |f k| := by
    have h := hm (2 * b) (Finset.mem_Ico.mpr ⟨by omega, hb'⟩)
    rw [hd b hb hb', abs_mul, abs_of_pos (by norm_num : (0:ℚ) < 2)] at h
    exact h
  have hk0 : |f k| ≤ 0 := by
    have h := hr k hk1 hkn
    rcases lt_trichotomy (2 * k) n with hlt | heq | hgt
    · linarith [small k hk1 hlt]
    · rw [show n - k = k by omega] at h
      rw [show f k = 0 by linarith, abs_zero]
    · have hb := small (n - k) (by omega) (by omega)
      rw [h, abs_neg] at hb
      linarith
  exact abs_nonpos_iff.mp ((hm a (Finset.mem_Ico.mpr ⟨ha,han⟩)).trans hk0)

/-- Only one label and diagonal beta integrals at this denominator are required. -/
theorem diagonal_weight (n : ℕ) (hn : 2 ≤ n) (L : MClass →ₗ[ℚ] ℚ)
    (hb : ∀ k : ℕ, 0 < k → 2 * k < n →
      L (mclass (betaIntegral (k / (n : ℂ)) (k / (n : ℂ)))) = 0)
    (a : ℕ) (ha : 0 < a) (han : a < n) :
    L (gammaClass (a / (n : ℚ))) = a / (n : ℚ) * L (mclass π) := by
  let f (k : ℕ) := L (gammaClass (k / (n : ℚ))) - k / (n : ℚ) * L (mclass π)
  have hnq : 0 < (n : ℚ) := by positivity
  have hr (k : ℕ) (hk : 0 < k) (hk' : k < n) : f (n - k) = -f k := by
    have hx : k / (n : ℚ) ∈ Set.Ioo 0 1 :=
      ⟨by positivity, (div_lt_one hnq).mpr (by exact_mod_cast hk')⟩
    have he := congrArg L (gammaClass_reflect hx)
    rw [map_add] at he
    unfold f
    rw [Nat.cast_sub hk'.le, sub_div, div_self hnq.ne']
    linarith
  have hd (k : ℕ) (hk : 0 < k) (hk' : 2 * k < n) : f (2 * k) = 2 * f k := by
    have hx : 0 < k / (n : ℚ) := by positivity
    have he := congrArg L (gammaClass_add hx hx)
    rw [map_add, map_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, hb k hk hk'] at he
    unfold f
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, two_mul]
    linarith
  exact sub_eq_zero.mp (folded_doubling n f hr hd a ha han)


/-- Only diagonal beta values up to and including 1/4. -/
noncomputable def quarterSpan : Submodule ℚ MClass :=
  Submodule.span ℚ {v | ∃ t : ℚ, 0 < t ∧ t ≤ 1/4 ∧ v = mclass (betaIntegral t t)}

theorem rational_power_two (x : ℚ) : mclass ((2 : ℂ) ^ (x : ℂ)) = 0 := by
  have h : (2 : ℂ) ≠ 0 := by norm_num
  rw [Complex.cpow_def_of_ne_zero h, mul_comm, ← Rat.smul_def, mclass_exp,
    map_smul]
  change x • mclass 2 = 0
  rw [mclass_eq_zero.mpr (show (2 : ℂ) ∈ qbar from ofNat_mem ..), smul_zero]

theorem duplication_class (x : ℚ) (hx : 0 < x) :
    gammaClass x + gammaClass (x + 1/2) =
      gammaClass (x+x) + mclass (Real.sqrt π) := by
  have h (y : ℚ) (hy : 0 < y) : Gamma y ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simpa using hy)
  have hpow : mclass ((2 : ℂ) ^ (1 - 2 * (x : ℂ))) = 0 := by
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one] using
      rational_power_two (1 - 2*x)
  have hne : (2 : ℂ) ^ (1 - 2 * (x : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hs : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hh : Gamma (2 * (x : ℂ)) ≠ 0 := by
    rw [two_mul,← Rat.cast_add]; exact h _ (by positivity)
  unfold gammaClass
  rw [← mclass_mul (h _ hx) (h _ (by positivity)),Rat.cast_add,Rat.cast_div,
    Rat.cast_one,Rat.cast_ofNat,Gamma_mul_Gamma_add_half,
    mclass_mul (mul_ne_zero hh hne) hs,
    mclass_mul hh hne,hpow,add_zero,two_mul,← Rat.cast_add]

theorem diagonal_fold (t : ℚ) (ht : 0 < t) (ht' : t < 1/2) (L : MClass →ₗ[ℚ] ℚ) :
    L (mclass (betaIntegral t t)) =
      L (mclass (betaIntegral ((1/2-t : ℚ) : ℂ) ((1/2-t : ℚ) : ℂ))) := by
  have hu : 0 < 1/2-t := by linarith
  have h1 := congrArg L (gammaClass_add ht ht)
  have h2 := congrArg L (gammaClass_add hu hu)
  have h3 := congrArg L (gammaClass_reflect
    (show t + 1/2 ∈ Set.Ioo (0 : ℚ) 1 from ⟨by linarith,by linarith⟩))
  have h4 := congrArg L (gammaClass_reflect
    (show t + t ∈ Set.Ioo (0 : ℚ) 1 from ⟨by linarith,by linarith⟩))
  have h5 := congrArg L (duplication_class t ht)
  have hs : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h6 := congrArg L (mclass_mul hs hs)
  rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le] at h6
  rw [show 1 - (t+1/2) = 1/2-t by ring] at h3
  rw [show 1/2-t + (1/2-t) = 1 - (t+t) by ring] at h2
  simp only [map_add] at h1 h2 h3 h4 h5 h6
  linarith

theorem quarter_vanish (L : MClass →ₗ[ℚ] ℚ)
    (hL : ∀ v ∈ quarterSpan, L v = 0) (t : ℚ) (ht : 0 < t) (ht' : t < 1/2) :
    L (mclass (betaIntegral t t)) = 0 := by
  by_cases h : t ≤ 1/4
  · exact hL _ (Submodule.subset_span ⟨t,ht,h,rfl⟩)
  rw [diagonal_fold t ht ht' L]
  exact hL _ (Submodule.subset_span ⟨1/2-t,by linarith,by linarith,rfl⟩)

theorem weight_rat (L : MClass →ₗ[ℚ] ℚ)
    (hL : ∀ v ∈ quarterSpan, L v = 0) {t : ℚ} (ht : 0 < t) (ht' : t < 1) :
    L (gammaClass t) = t * L (mclass π) := by
  have hm := Rat.num_pos.mpr ht
  have hn : (t.num.toNat : ℤ) = t.num := Int.toNat_of_nonneg hm.le
  have he : (t.num.toNat : ℚ) / t.den = t := by
    rw [← Int.cast_natCast,hn,Rat.num_div_den]
  have hnd : 0 < (t.den : ℚ) := by exact_mod_cast t.den_pos
  have hlt : t.num.toNat < t.den := by exact_mod_cast (div_lt_one hnd).mp (he.trans_lt ht')
  have hv (k : ℕ) (hk : 0 < k) (hkn : 2 * k < t.den) :
      L (mclass (betaIntegral (k / (t.den : ℂ)) (k / (t.den : ℂ)))) = 0 := by
    have h : (k : ℚ) / t.den < 1 / 2 := by
      rw [div_lt_div_iff₀ hnd (by norm_num : (0:ℚ)<2),one_mul,mul_comm]
      exact_mod_cast hkn
    simpa only [Rat.cast_div, Rat.cast_natCast] using quarter_vanish L hL _ (by positivity) h
  have h := diagonal_weight t.den (by omega) L hv t.num.toNat (by omega) hlt
  rwa [he] at h

theorem proper_vanish (L : MClass →ₗ[ℚ] ℚ)
    (hL : ∀ v ∈ quarterSpan, L v = 0) (x y : ℚ) (hx : 0 < x) (hy : 0 < y)
    (hxy : x+y < 1) : L (mclass (betaIntegral x y)) = 0 := by
  have h := congrArg L (gammaClass_add hx hy)
  rw [map_add, map_add, weight_rat L hL hx (by linarith),
    weight_rat L hL hy (by linarith), weight_rat L hL (add_pos hx hy) hxy] at h
  linarith

noncomputable def properSpan : Submodule ℚ MClass :=
  Submodule.span ℚ {v | ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x+y < 1 ∧ v = mclass (betaIntegral x y)}

theorem proper_eq_quarter : properSpan = quarterSpan := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨x,y,hx,hy,hxy,rfl⟩
    by_contra h
    have hq := mt (Submodule.Quotient.mk_eq_zero quarterSpan).mp h
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℚ hq
    apply hl
    exact proper_vanish (l.comp quarterSpan.mkQ)
      (fun v hv => by rw [LinearMap.comp_apply,Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero quarterSpan).mpr hv,map_zero]) x y hx hy hxy
  · apply Submodule.span_le.mpr
    rintro v ⟨t,ht,ht',rfl⟩
    exact Submodule.subset_span ⟨t,t,ht,ht,by linarith,rfl⟩

structure PeriodWeight where
  w : ℂ → ℚ
  mul {x y : ℂ} : x ≠ 0 → y ≠ 0 → w (x * y) = w x + w y
  alg {z : ℂ} : IsAlgebraic ℚ z → w z = 0
  pi : w (π : ℂ) = 1
  beta (x y : ℚ) : 0 < x → 0 < y → x + y < 1 → w (betaIntegral x y) = 0


theorem weight_of_quarter (h : mclass π ∉ quarterSpan) :
    Nonempty PeriodWeight := by
  have hq := mt (Submodule.Quotient.mk_eq_zero quarterSpan).mp h
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ hq
  let L := l.comp quarterSpan.mkQ
  have hL (v) (hv : v ∈ quarterSpan) : L v = 0 := by
    rw [show L = l.comp quarterSpan.mkQ from rfl, LinearMap.comp_apply,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero quarterSpan).mpr hv,map_zero]
  refine ⟨⟨fun z => L (mclass z), ?_, ?_, hl, proper_vanish L hL⟩⟩
  · intro x y hx hy
    rw [mclass_mul hx hy,map_add]
  · intro z hz
    rw [mclass_eq_zero.mpr (mem_algebraicClosure_iff.mpr hz),map_zero]


noncomputable def liftWeight (W : PeriodWeight) : MClass →ₗ[ℚ] ℚ :=
  let f : ℂ →+ ℚ :=
    { toFun := fun z => W.w (exp z)
      map_zero' := by rw [exp_zero]; exact W.alg isAlgebraic_one
      map_add' := fun x y => by rw [exp_add, W.mul (exp_ne_zero x) (exp_ne_zero y)] }
  logSpace.liftQ f.toRatLinearMap (by
    intro z hz
    exact W.alg (mem_algebraicClosure_iff.mp ((mem_logSpace z).mp hz)))

theorem liftWeight_spec (W : PeriodWeight) (z : ℂ) : liftWeight W (mclass z) = W.w z := by
  by_cases hz : z = 0
  · rw [hz,mclass_zero,map_zero,W.alg isAlgebraic_zero]
  change W.w (exp (log z)) = W.w z
  rw [exp_log hz]

theorem quarter_separation (W : PeriodWeight) : mclass π ∉ quarterSpan := by
  have hl : quarterSpan ≤ LinearMap.ker (liftWeight W) := by
    apply Submodule.span_le.mpr
    rintro v ⟨t,ht,ht',rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [liftWeight_spec,W.beta t t ht ht (by linarith)]
  intro h
  have e := LinearMap.mem_ker.mp (hl h)
  rw [liftWeight_spec, W.pi] at e
  exact one_ne_zero e

theorem quarter_iff : mclass π ∉ quarterSpan ↔ Nonempty PeriodWeight :=
  ⟨weight_of_quarter, fun ⟨W⟩ => quarter_separation W⟩

end QuarterGamma

namespace GammaSquare
open Complex Finset QuarterGamma
open scoped Real
noncomputable def G (n j : ℕ) : ℂ := Gamma (j / (n : ℂ))

noncomputable def B (n : ℕ) (ij : ℕ × ℕ) : ℂ :=
  betaIntegral (ij.1 / (n : ℂ)) (ij.2 / (n : ℂ))

theorem re_pos {n i : ℕ} (hn : 0 < n) (hi : 0 < i) : 0 < (i / (n : ℂ)).re := by
  rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_div, ofReal_re]
  positivity

theorem add_identity {n i j : ℕ} (hn : 0 < n) (hi : 0 < i) (hj : 0 < j) :
    G n (i + j) * B n (i,j) = G n i * G n j := by
  unfold G B
  rw [Gamma_mul_Gamma_eq_betaIntegral (re_pos hn hi) (re_pos hn hj),
    Nat.cast_add, add_div]

noncomputable def S (n i : ℕ) : ℂ := sin (π * (i / (n : ℂ)))

-- Generalizes the sine lemma of @Cameron-Lyons via the LTS Wiki.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Transcendental.transcendental_gamma_one_div.R1.lean
theorem S_alg (n i : ℕ) : IsAlgebraic ℚ (S n i) := by
  let q := i / (n : ℚ)
  obtain ⟨p, hp_ne, hp_root⟩ := Real.isAlgebraic_sin_rat_mul_pi q
  have hq : IsAlgebraic ℚ (Real.sin ((q : ℝ) * Real.pi)) :=
    ⟨p.map (algebraMap ℤ ℚ),
      (Polynomial.map_ne_zero_iff
        (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)).mpr hp_ne,
      by rw [Polynomial.aeval_map_algebraMap, hp_root]⟩
  have he : S n i = (Real.sin ((q : ℝ) * Real.pi) : ℂ) := by
    rw [S, ofReal_sin, ofReal_mul, mul_comm]
    simp [q]
  rw [he]
  exact hq.algebraMap

theorem G_ne {n i : ℕ} (hn : 0 < n) (hi : 0 < i) : G n i ≠ 0 :=
  Gamma_ne_zero_of_re_pos (re_pos hn hi)

theorem reflection {n i : ℕ} (hi : 0 < i) (hin : i < n) :
    G n i * G n (n - i) * S n i = (π : ℂ) := by
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h₁ : G n i * G n (n - i) = (π : ℂ) / S n i := by
    rw [G,G,Nat.cast_sub hin.le, sub_div, div_self h, Gamma_mul_Gamma_one_sub]
    rfl
  have hs : S n i ≠ 0 := by
    intro he
    rw [he,div_zero] at h₁
    exact mul_ne_zero (G_ne (by omega) hi) (G_ne (by omega) (by omega)) h₁
  exact (eq_div_iff hs).mp h₁

noncomputable def squareProducts : Submonoid ℂ :=
  Submonoid.closure {z | IsAlgebraic ℚ z ∨ z = (π : ℂ) ∨
      ∃ n i j : ℕ, 0 < i ∧ i < n ∧ 0 < j ∧ j < n ∧ z = B n (i,j)}

theorem square_beta {n i j : ℕ} (hi : 0 < i) (hin : i < n) (hj : 0 < j) (hjn : j < n) :
    B n (i,j) ∈ squareProducts :=
  Submonoid.subset_closure (Or.inr (Or.inr ⟨n,i,j,hi,hin,hj,hjn,rfl⟩))

theorem S_ne {n i : ℕ} (hi : 0 < i) (hin : i < n) : S n i ≠ 0 := by
  intro hz
  have he := reflection hi hin
  rw [hz,mul_zero] at he
  exact (show (π : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) he.symm

theorem shift {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    G n (n+d) = (d / (n : ℂ)) * G n d := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [G,G,Nat.cast_add,add_div,div_self hn',add_comm,Gamma_add_one _ (div_ne_zero hd' hn')]



variable (W : PeriodWeight)

theorem weight_add {n i j : ℕ} (hn : 0 < n) (hi : 0 < i) (hj : 0 < j) :
    W.w (G n (i+j)) + W.w (B n (i,j)) = W.w (G n i) + W.w (G n j) := by
  have h := add_identity hn hi hj
  have hb : B n (i,j) ≠ 0 := right_ne_zero_of_mul (show G n (i+j) * B n (i,j) ≠ 0 by
    rw [h]; exact mul_ne_zero (G_ne hn hi) (G_ne hn hj))
  rw [← W.mul (G_ne hn (by omega : 0 < i+j)) hb, h, W.mul (G_ne hn hi) (G_ne hn hj)]

theorem weight_linear {n i : ℕ} (hi : 0 < i) (hin : i < n) :
    W.w (G n i) = i * W.w (G n 1) := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hn : 0 < n := by omega
    have hx : 0 < (k : ℚ) / n := by positivity
    have hy : 0 < (1 : ℚ) / n := by positivity
    have hxy : (k : ℚ) / n + 1 / n < 1 := by
      rw [← add_div, div_lt_one (by positivity : (0 : ℚ) < n)]
      exact_mod_cast hin
    have hb : W.w (B n (k,1)) = 0 := by
      simpa only [B, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Nat.cast_one]
        using W.beta _ _ hx hy hxy
    have e := weight_add W hn hk one_pos
    rw [hb,add_zero,ih (by omega)] at e
    rw [e,Nat.cast_succ,add_mul,one_mul]

theorem weight_gamma {n i : ℕ} (hi : 0 < i) (hin : i < n) :
    W.w (G n i) = (i : ℚ) / n := by
  have hn : 0 < n := by omega
  have hni : 0 < n-i := by omega
  have h := congrArg W.w (reflection hi hin)
  rw [W.mul (mul_ne_zero (G_ne hn hi) (G_ne hn hni)) (S_ne hi hin),
    W.alg (S_alg n i),add_zero,W.pi, W.mul (G_ne hn hi) (G_ne hn hni),
    weight_linear W hi hin,weight_linear W hni (by omega),← add_mul,
    ← Nat.cast_add, Nat.add_sub_of_le hin.le] at h
  rw [weight_linear W hi hin,eq_div_iff (by positivity : (n : ℚ) ≠ 0),
    mul_assoc, mul_comm (W.w _),h,mul_one]

theorem weight_beta {n i j : ℕ} (hi : 0 < i) (hin : i < n) (hj : 0 < j) (hjn : j < n) :
    W.w (B n (i,j)) = if i + j < n then 0 else 1 := by
  have hn : 0 < n := by omega
  have ne : (n : ℚ) ≠ 0 := by positivity
  have h := weight_add W hn hi hj
  rw [weight_gamma W hi hin, weight_gamma W hj hjn, ← add_div, ← Nat.cast_add] at h
  rcases lt_trichotomy (i+j) n with hs|hs|hs
  · rw [ite_eq_left hs]
    rw [weight_gamma W (by omega) hs] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  · rw [ite_eq_right (by omega)]
    have he : G n n = 1 := by
      rw [G,div_self (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0),Gamma_one]
    rwa [hs,he, W.alg isAlgebraic_one, zero_add,div_self ne] at h
  · let d := i+j-n
    have hd : 0 < d := by unfold d; omega
    have he : i+j = n+d := by unfold d; omega
    have hq : IsAlgebraic ℚ (d / (n : ℂ)) := by
      rw [div_eq_mul_inv]
      exact (isAlgebraic_natCast d).mul (isAlgebraic_natCast n).inv
    rw [ite_eq_right (by omega)]
    rw [he,shift hn hd,W.mul (div_ne_zero (Nat.cast_ne_zero.mpr hd.ne' : (d : ℂ) ≠ 0)
      (Nat.cast_ne_zero.mpr hn.ne' : (n : ℂ) ≠ 0)) (G_ne hn hd),W.alg hq,zero_add,
      weight_gamma W hd (by omega),Nat.cast_add,add_div,div_self ne] at h
    linarith

theorem nonnegative {x : ℂ} (hx : x ∈ squareProducts) : 0 ≤ W.w x := by
  unfold squareProducts at hx
  induction hx using Submonoid.closure_induction with
  | mem z hz =>
    rcases hz with hq | rfl | ⟨n,i,j,hi,hin,hj,hjn,rfl⟩
    · exact (W.alg hq).ge
    · rw [W.pi]; exact zero_le_one
    · rw [weight_beta W hi hin hj hjn]; split <;> norm_num
  | one => exact (W.alg isAlgebraic_one).ge
  | mul x y _ _ hx hy =>
    by_cases h : x*y = 0
    · rw [h, W.alg isAlgebraic_zero]
    rw [W.mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
    exact add_nonneg hx hy

include W in
theorem no_reciprocal_pi : (π : ℂ)⁻¹ ∉ squareProducts := by
  intro h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he := W.mul hπ (inv_ne_zero hπ)
  rw [mul_inv_cancel₀ hπ, W.alg isAlgebraic_one, W.pi] at he
  linarith [nonnegative W h]

theorem prod_weight {ι : Type} (s : Finset ι) (a n : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < a i) (hn : ∀ i ∈ s, a i < n i) :
    W.w (∏ i ∈ s, G (n i) (a i)) = ∑ i ∈ s, (a i : ℚ) / (n i : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty]; exact W.alg isAlgebraic_one
  | @insert i s hi ih =>
    have ha' : ∀ j ∈ s, 0 < a j := fun j hj => ha j (mem_insert_of_mem hj)
    have hn' : ∀ j ∈ s, a j < n j := fun j hj => hn j (mem_insert_of_mem hj)
    have hia := ha i (mem_insert_self ..)
    have hin := hn i (mem_insert_self ..)
    have hne : (∏ j ∈ s, G (n j) (a j)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun j hj => G_ne ((ha' j hj).trans (hn' j hj)) (ha' j hj))
    rw [prod_insert hi, sum_insert hi, W.mul (G_ne (hia.trans hin) hia) hne,
      weight_gamma W hia hin, ih ha' hn']

include W in
theorem prod_transcendental {ι : Type} {s : Finset ι} (hs : s.Nonempty) (a n : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < a i) (hn : ∀ i ∈ s, a i < n i) :
    Transcendental ℚ (∏ i ∈ s, G (n i) (a i)) := by
  intro h
  have he := W.alg h
  rw [prod_weight W s a n ha hn] at he
  have hp : 0 < ∑ i ∈ s, (a i : ℚ) / (n i : ℚ) :=
    sum_pos (fun i hi => div_pos (by exact_mod_cast ha i hi)
      (by exact_mod_cast (ha i hi).trans (hn i hi))) hs
  exact hp.ne' he

include W in
theorem fractional (n a : ℕ) (ha : 0 < a) (han : a < n) :
    Transcendental ℚ (Real.Gamma (a / (n : ℝ))) := by
  intro h
  have hx : IsAlgebraic ℚ (G n a) := by
    rw [G,← ofReal_natCast,← ofReal_natCast,← ofReal_div,Gamma_ofReal]
    exact h.algebraMap
  have he := W.alg hx
  rw [weight_gamma W ha han] at he
  have hn := ha.trans han
  exact (by positivity : (0 : ℚ) < a / (n : ℚ)).ne' he


include W in
theorem rat_interval
    (x : ℚ) (hx : x ∈ Set.Ioo 0 1) :
    Transcendental ℚ (Real.Gamma (x : ℝ)) := by
  have hm := Rat.num_pos.mpr hx.1
  have hn : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg hm.le
  have he : (x.num.toNat : ℚ) / x.den = x := by
    rw [← Int.cast_natCast,hn,Rat.num_div_den]
  have he' : (x.num.toNat : ℚ) / x.den < 1 := he.trans_lt hx.2
  have hnd : 0 < (x.den : ℚ) := by exact_mod_cast x.den_pos
  have hlt : x.num.toNat < x.den := by exact_mod_cast (div_lt_one hnd).mp he'
  rw [Rat.cast_def, ← hn, Int.cast_natCast]
  exact fractional W _ _ (by omega) hlt

theorem shift_alg_iff {y : ℚ} (hy : y ≠ 0) :
    IsAlgebraic ℚ (Real.Gamma ((y + 1 : ℚ) : ℝ)) ↔ IsAlgebraic ℚ (Real.Gamma (y : ℝ)) := by
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  rw [Rat.cast_add, Rat.cast_one, Real.Gamma_add_one hy']
  have halg : IsAlgebraic ℚ (y : ℝ) := isAlgebraic_ratCast ℚ y
  refine ⟨fun h => ?_,fun h => halg.mul h⟩
  have h' := halg.inv.mul h
  rwa [← mul_assoc,inv_mul_cancel₀ hy',one_mul] at h'

theorem shift_alg {x : ℚ} (hx : Int.fract x ≠ 0)
    (h : IsAlgebraic ℚ (Real.Gamma (x : ℝ))) (z : ℤ) :
    IsAlgebraic ℚ (Real.Gamma ((x + (z : ℚ) : ℚ) : ℝ)) := by
  have hne (k : ℤ) : x + (k : ℚ) ≠ 0 := by
    intro he
    have hf := Int.fract_add_intCast x k
    rw [he,Int.fract_zero] at hf
    exact hx hf.symm
  induction z using Int.induction_on with
  | zero => simpa using h
  | succ k ih =>
    rw [Int.cast_add,Int.cast_one,← add_assoc]
    exact (shift_alg_iff (hne _)).mpr ih
  | pred k ih =>
    apply (shift_alg_iff (hne _)).mp
    rwa [Int.cast_sub,Int.cast_one,add_assoc,sub_add_cancel]

include W in
theorem all_nonintegral
    (x : ℚ) (hx : ¬ ∃ z : ℤ, x = z) :
    Transcendental ℚ (Real.Gamma (x : ℝ)) := by
  intro h
  have hf : Int.fract x ≠ 0 := by
    intro he
    obtain ⟨z,hz⟩ := Int.fract_eq_zero_iff.mp he
    exact hx ⟨z,hz.symm⟩
  have h0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) hf.symm
  apply rat_interval W _ ⟨h0, Int.fract_lt_one x⟩
  have ht := shift_alg hf h (-⌊x⌋)
  rw [Int.cast_neg,← sub_eq_add_neg] at ht
  exact ht

end GammaSquare

open scoped Real

theorem QuarterGamma.root_of_quarter
    (h : mclass π ∉ quarterSpan) :
    ∀ n : ℕ, 2 ≤ n → Transcendental ℚ (Real.Gamma (1 / (n : ℝ))) := by
  obtain ⟨W⟩ := weight_of_quarter h
  intro n hn
  simpa only [Nat.cast_one] using GammaSquare.fractional W n 1 one_pos (by omega)

namespace QuarterGamma

theorem weight_exists : Nonempty PeriodWeight := by
  obtain ⟨W⟩ := GammaReciprocal.exists_period_weight
  exact ⟨⟨W.w, W.mul, W.alg, W.pi, W.beta⟩⟩

theorem separation : mclass π ∉ quarterSpan :=
  quarter_iff.mpr weight_exists

theorem target (n : ℕ) (hn : 2 ≤ n) :
    Transcendental ℚ (Real.Gamma (1 / (n : ℝ))) :=
  root_of_quarter separation n hn

end QuarterGamma
namespace GammaSquare

open QuarterGamma

theorem rational_gamma (x : ℚ) (hx : ¬ ∃ z : ℤ, x = z) :
    Transcendental ℚ (Real.Gamma (x : ℝ)) := by
  obtain ⟨W⟩ := weight_exists
  exact all_nonintegral W x hx

theorem gamma_products {ι : Type} {s : Finset ι} (hs : s.Nonempty) (a n : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < a i) (hn : ∀ i ∈ s, a i < n i) :
    Transcendental ℚ (∏ i ∈ s, G (n i) (a i)) := by
  obtain ⟨W⟩ := weight_exists
  exact prod_transcendental W hs a n ha hn

theorem no_inverse_pi : (Real.pi : ℂ)⁻¹ ∉ squareProducts := by
  obtain ⟨W⟩ := weight_exists
  exact no_reciprocal_pi W

end GammaSquare
