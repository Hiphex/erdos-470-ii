module

public import Weird470.TransferPrime

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}


theorem ev_real (C : ℝ) : ∀ᶠ X : ℕ in atTop, C ≤ (X:ℝ) :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop C)

theorem ev_log (C : ℝ) : ∀ᶠ X : ℕ in atTop, C ≤ log (X:ℝ) :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

theorem ev_pow (ha : 0 < a) (C : ℝ) : ∀ᶠ X : ℕ in atTop, C ≤ (X:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

theorem ev_pow_one : ∀ᶠ X : ℕ in atTop, 1 < (X:ℝ) :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop 1)

theorem ev_log_pow (ha : 0 < a) : ∀ᶠ X : ℕ in atTop, log (X:ℝ) ≤ (X:ℝ)^a := by
  filter_upwards [eventually_log_floor ha] with X h
  exact h.2.trans (Nat.floor_le (by positivity))

theorem ev_smaller (hab : a < b) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C*(X:ℝ)^a ≤ (X:ℝ)^b := by
  filter_upwards [ev_pow (sub_pos.mpr hab) C,ev_pow_one] with X h hX
  rwa [Real.rpow_sub (by positivity),le_div_iff₀ (by positivity)] at h

theorem ev_ratio (hab : a < b) (C : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, C*(X:ℝ)^a ≤ η*(X:ℝ)^b := by
  filter_upwards [ev_smaller hab (C/η)] with X h
  rwa [div_mul_eq_mul_div,div_le_iff₀ hη,mul_comm _ η] at h

lemma pow_cast {x y : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ y)^n = x^(y*n) := (Real.rpow_mul_natCast hx y n).symm

lemma ev_primeTail (hc : 1 ≤ C) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, log (X:ℝ) * primeTail X C ≤ η := by
  filter_upwards [ev_pow_one,ev_real C,ev_log_pow (by norm_num : (0:ℝ) < 0.01),
      ev_ratio (by norm_num : (0.52:ℝ) < 0.65) (4*√C*C) hη] with X hX hC hw hh
  have hW := log_pos hX
  have h₁ : log (C*X) ≤ 2*log (X:ℝ) := by
    rw [log_mul (by positivity) (by positivity)]
    linarith only [log_le_log (by positivity) hC]
  have h₂ : 0 ≤ log (C*X) := log_nonneg (one_le_mul_of_one_le_of_one_le hc hX.le)
  unfold primeTail
  rw [Real.sqrt_mul (by positivity : 0 ≤ C),Real.sqrt_eq_rpow (X:ℝ)]
  calc
    _ ≤ (X:ℝ)^(0.01:ℝ) * (2*(√C*(X:ℝ)^((1:ℝ)/2))*(2*(X:ℝ)^(0.01:ℝ)) *
        (C/(X:ℝ)^(0.65:ℝ))) := by
      have hh' := h₁.trans (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2))
      gcongr
    _ = (4*√C*C)*(X:ℝ)^(0.52:ℝ)/(X:ℝ)^(0.65:ℝ) := by
      rw [show (0.52:ℝ) = 0.01+1/2+0.01 by norm_num,
        Real.rpow_add (by positivity),Real.rpow_add (by positivity)]
      ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hh

lemma floor_pow_upper (hX : 1 < (X:ℝ)) (h : a * k ≤ b) :
    ⌊(X:ℝ)^a⌋₊^k ≤ ⌊(X:ℝ)^b⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) k).trans
    ((pow_cast (by positivity) _).trans_le (rpow_le_rpow_of_exponent_le hX.le h))

lemma floor_pow_lower (hX : 1 < (X:ℝ)) (hk : 1 ≤ K) (hδ : (K:ℝ)*δ = 2) :
    X^2 < (⌊(X:ℝ)^δ⌋₊+1)^K := by
  have he : ((X:ℝ)^δ)^K = (X:ℝ)^2 := by
    rw [pow_cast (by positivity),mul_comm δ,hδ]
    norm_num
  have ht := pow_lt_pow_left₀ (Nat.lt_floor_add_one ((X:ℝ)^δ)) (by positivity) (by omega : K ≠ 0)
  rw [he] at ht
  exact_mod_cast ht

variable {L D P : ℕ} {A : ℝ}

def maxProd (X : ℕ) (C a : ℝ) := ⌊C*(X:ℝ)^a⌋₊

structure Setting (δ A : ℝ) (K L : ℕ) : Prop where
  small : δ ≤ 0.001
  pos : 0 < δ
  number : (K:ℝ)*δ = 2
  k : 1 ≤ K
  cutoff : δ*((20*L:ℕ):ℝ) ≤ 0.01
  large : 1 ≤ A
  length : 40+16*exp A ≤ L

lemma ev_floor_log (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ δ*log (X:ℝ) ∧
       δ*log (X:ℝ) ≤ log ((⌊(X:ℝ)^δ⌋₊:ℝ)+1) := by
  filter_upwards [ev_log (1/δ),ev_pow_one] with X h hX
  rw [div_le_iff₀ hδ,mul_comm] at h
  refine ⟨h,?_⟩
  rw [← log_rpow (by positivity)]
  exact log_le_log (by positivity) (Nat.lt_floor_add_one _).le

lemma Setting.ev_located (t : Setting δ A K L) (hC : 1 ≤ C) :
    ∀ᶠ X : ℕ in atTop, Located X ⌊(X:ℝ)^δ⌋₊ K C := by
  filter_upwards [ev_floor_log t.pos,ev_pow_one,eventually_log_floor t.pos,
    ev_smaller (by have := t.small; linarith : δ < 1) (C+1)] with X h hX hz hc
  refine ⟨hC,hX,?_,h.1.trans h.2,hz.1,floor_pow_lower hX t.k t.number⟩
  rw [Real.rpow_one] at hc
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^δ))
    (by positivity : 0 ≤ C)).trans_lt
      ((mul_lt_mul_of_pos_right (by linarith : C < C+1) (by positivity)).trans_le hc)

lemma prod_pow_eq (hX : 1 < (X:ℝ)) (C a : ℝ) :
    C*(X:ℝ)^a * (X:ℝ)^(1-a) = C*X := by
  rw [mul_assoc,← Real.rpow_add (by positivity),add_sub_cancel,Real.rpow_one]

lemma prod_upper (hX : 1 < (X:ℝ)) (hC : 1 ≤ C) (a : ℝ) :
    (maxProd X C a:ℝ)*⌊(X:ℝ)^(1-a)⌋₊ ≤ C*X ∧
    C*X < ((maxProd X C a:ℝ)+1)*((⌊(X:ℝ)^(1-a)⌋₊:ℝ)+1) := by
  unfold maxProd
  rw [← prod_pow_eq hX C a]
  exact ⟨mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
      (by positivity) (by positivity),
    mul_lt_mul_of_pos' (Nat.lt_floor_add_one _) (Nat.lt_floor_add_one _)
      (by positivity) (by positivity)⟩

lemma prod_level (hX : 1 < (X:ℝ)) (hC : 1 ≤ C) (hc : C ≤ (X:ℝ)^(0.01:ℝ)) (a : ℝ) :
    maxProd X C a * ⌊(X:ℝ)^(0.01:ℝ)⌋₊ ≤ ⌊(X:ℝ)^(a+0.02:ℝ)⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul, maxProd]
  refine (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [show a+(0.02:ℝ) = 0.01+a+0.01 by ring,
    Real.rpow_add (by positivity),Real.rpow_add (by positivity)]
  gcongr

lemma Setting.ev_sizes (t : Setting δ A K L) (hC : 1 ≤ C)
    (ha : 0.35 ≤ a) (hb : a ≤ 0.6) :
    ∀ᶠ X : ℕ in atTop,
      Sizes X ⌊(X:ℝ)^δ⌋₊ K ⌊(X:ℝ)^(0.01:ℝ)⌋₊ (maxProd X C a)
        ⌊(X:ℝ)^(1-a)⌋₊ ⌊(X:ℝ)^(a+0.02:ℝ)⌋₊ C := by
  filter_upwards [t.ev_located hC,ev_real C,ev_pow (by norm_num : (0:ℝ)<0.01) C,
    ev_smaller (by linarith : a < 2) C] with X h hc hc' hh
  have hx := h.hx
  have hl := prod_upper hx hC a
  refine ⟨hx,hC,hc,h.hz,h.zlarge,?_,?_,?_,?_,hl.1,hl.2,prod_level hx hC hc' a⟩
  · exact (floor_pow_upper hx (by push_cast; linarith [t.small] : δ * ((4:ℕ):ℝ) ≤ a)).trans
      (Nat.floor_mono (le_mul_of_one_le_left (by positivity) hC))
  · apply lt_of_le_of_lt _ h.upper
    have hu := (Nat.floor_le (by positivity : 0 ≤ C*(X:ℝ)^a)).trans hh
    norm_num at hu
    exact_mod_cast hu
  · exact Nat.floor_pos.mpr (one_le_rpow hx.le (by linarith))
  · have hu := (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^(1-a))).trans
      (rpow_le_rpow_of_exponent_le hx.le (by linarith : 1-a ≤ 2))
    norm_num at hu
    exact_mod_cast hu

end Transfer
end Erdos470.Elementary
end
