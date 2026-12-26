module

public import Weird470.WeightedTarget

/-!
# Spacing after restriction to two residue classes

Dividing the phase by v reduces the spacing by v. We may retain the
original upper bound for the whole phase range, which costs one factor
of v in the geometric-sum estimate.
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Lattice

variable {X M m n c i j K ℓ w u v R : ℕ}

private lemma slope_error (hℓ : 1 ≤ ℓ) (hj : j*ℓ ≤ m) (hm : 0 < m) (X : ℕ) :
    |cellAngle X j m - (j:ℝ)*X/(m:ℝ)^2| ≤ 1/(ℓ:ℝ) := by
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hu : (j:ℝ)/m ≤ 1/(ℓ:ℝ) := by
    rw [div_le_div_iff₀ hm' hp, one_mul]
    exact_mod_cast hj
  have he : |(↑(X/m:ℕ):ℝ)-(X:ℝ)/m| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr Nat.cast_div_le)]
    linarith [quotient_upper X hm]
  unfold cellAngle
  rw [show (j:ℝ)*↑(X/m:ℕ)/m-j*X/(m:ℝ)^2 =
      (j:ℝ)/m*(↑(X/m:ℕ)-X/(m:ℝ)) by field_simp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)/m)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (j:ℝ)/m)).trans
    (by rw [mul_one]; exact hu)

private lemma slope_distance (hM : 1 ≤ M) (hm : M ≤ m) (hn : n ≤ 2*M)
    (hmn : m + ℓ ≤ n) (X j : ℕ) :
    (j:ℝ)*X/(n:ℝ)^2 + (j:ℝ)*X*ℓ/(8*(M:ℝ)^3) ≤ (j:ℝ)*X/(m:ℝ)^2 := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm₂ : (m:ℝ) ≤ 2*M := by exact_mod_cast (by omega : m ≤ 2*M)
  have hn₂ : (n:ℝ) ≤ 2*M := by exact_mod_cast hn
  have h₁ : (ℓ:ℝ) ≤ n - (m:ℝ) := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hmn
  have h₂ : 2*(M:ℝ) ≤ n + (m:ℝ) := by exact_mod_cast (by omega : 2*M ≤ n + m)
  have hn₀ : 0 ≤ (n:ℝ)-m := (Nat.cast_nonneg _).trans h₁
  rw [add_comm, ← le_sub_iff_add_le]
  calc
    _ = (j:ℝ)*X*ℓ*(2*M) / ((2*(M:ℝ))^2*(2*M)^2) := by field_simp; ring
    _ ≤ (j:ℝ)*X*(n-m:ℝ)*(n+m:ℝ) / ((m:ℝ)^2*(n:ℝ)^2) := by gcongr
    _ = _ := by field_simp; ring

private lemma res_geom_sum (hM : 1 ≤ M) (hMX : M ≤ X) (hs : M^2 ≤ 2*X)
    (hℓ : 1 ≤ ℓ) (hw : 2*ℓ ≤ M) (hℓw : ℓ ≤ w) (hv : 1 ≤ v) (hr : j*ℓ ≤ M) (hd : j*X*ℓ^2 ≤ M^3)
    (hj : 1 ≤ j) :
    (∑ c ∈ range (M/w), geom ℓ (cellAngle X j (cellStart M w c)/v)) ≤
      10000 * v * (M:ℝ)*logScale X/ℓ := by
  let P := (j:ℝ)*X/(M:ℝ)^2
  let d := (j:ℝ)*X*ℓ/(8*(M:ℝ)^3)/v
  let f (c : ℕ) := (j:ℝ)*X/(cellStart M w c:ℝ)^2/v
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hx : (0:ℝ) < X := by exact_mod_cast (hM.trans hMX)
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hv₀ := zero_lt_one.trans_le hv'
  have hd' : 0 < d := by unfold d; positivity
  have hP : 1/2 ≤ P := by
    unfold P
    rw [le_div_iff₀ (by positivity)]
    have hu : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    nlinarith [show (M:ℝ)^2 ≤ 2*X by exact_mod_cast hs]
  have hdℓ : (ℓ:ℝ)*d ≤ 1 := by
    unfold d
    apply le_trans (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hv') hp.le)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [show (j:ℝ)*X*ℓ^2 ≤ (M:ℝ)^3 by exact_mod_cast hd,
      show 0 ≤ (M:ℝ)^3 by positivity]
  have hf (c : ℕ) (hc : c ∈ range (M/w)) : 0 ≤ f c ∧ f c ≤ P := by
    unfold f P
    refine ⟨by positivity, ?_⟩
    apply (div_le_self (by positivity) hv').trans
    have := (cellStart_bounds hc).1
    gcongr
  have hsep (i : ℕ) (hi : i ∈ range (M/w)) (k : ℕ) (hk : k ∈ range (M/w))
      (hik : i < k) : f k + d ≤ f i := by
    unfold f d
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hv₀.le
    apply slope_distance hM (cellStart_bounds hi).1
    · have := (cellStart_bounds hk).2
      omega
    · have ht := Nat.mul_le_mul_right w (show i+1 ≤ k from hik)
      rw [Nat.add_mul, Nat.one_mul] at ht
      unfold cellStart
      omega
  have hy (c : ℕ) (hc : c ∈ range (M/w)) : |cellAngle X j (cellStart M w c)/v - f c| ≤ 1/(ℓ:ℝ) :=
    by
      unfold f
      rw [← sub_div,abs_div,abs_of_pos hv₀]
      exact (div_le_self (abs_nonneg _) hv').trans
        (slope_error hℓ (hr.trans (cellStart_bounds hc).1) (hM.trans (cellStart_bounds hc).1) X)
  apply (geom_perturbed hℓ (by omega : ℓ ≤ 2*X+2) hd' hP hdℓ hf hsep hy).trans
  have he : 100 * P / d = 800*v*(M:ℝ)/ℓ := by unfold P d; field_simp; ring
  rw [he, div_mul_eq_mul_div]
  have := logScale_pos X
  gcongr
  norm_num

def resAngle (X u v j m : ℕ) :=
  (j:ℝ) * (↑(u*(X/m):ℕ):ℝ) / (↑(m*v):ℝ)

def resProgressionLoss (X ℓ K u v m : ℕ) :=
  (ℓ:ℝ)*logScale X/K + ∑ j ∈ Icc 1 K, (j:ℝ)⁻¹ * geom ℓ (resAngle X u v j m)

theorem resProgressionLoss_nonneg (X ℓ K u v m : ℕ) :
    0 ≤ resProgressionLoss X ℓ K u v m := by
  have := logScale_pos X
  exact add_nonneg (by positivity)
    (sum_nonneg fun _ _ => mul_nonneg (by positivity) (geom_nonneg _ _))

theorem resProgressionLoss_sum (hM : 1 ≤ M) (hMX : M ≤ X) (hs : M^2 ≤ 2*X)
    (hℓ : 1 ≤ ℓ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : u ≤ R^2) (hv' : v ≤ R^2)
    (hw : 2*ℓ ≤ M) (hb : 2*K ≤ M) (hr : K*R^2*ℓ ≤ M) (hd : K*R^2*X*ℓ^2 ≤ M^3) :
    (∑ c ∈ range (M/(u*ℓ)), resProgressionLoss X ℓ K u v (cellStart M (u*ℓ) c)) ≤
      M*logScale X * ((1:ℝ)/K + 10000*(R:ℝ)^2*logScale X/ℓ) := by
  have hlog := logScale_pos X
  simp only [resProgressionLoss, sum_add_distrib, sum_const, nsmul_eq_mul, card_range]
  have hw' : ℓ ≤ u*ℓ := Nat.le_mul_of_pos_left _ hu
  rw [mul_add]
  apply add_le_add
  · have he : (↑(M/(u*ℓ):ℕ):ℝ)*ℓ ≤ M := by
      exact_mod_cast (Nat.mul_le_mul_left (M/(u*ℓ)) hw').trans (Nat.div_mul_le_self M (u*ℓ))
    exact le_trans (le_of_eq (show (↑(M/(u*ℓ):ℕ):ℝ)*((ℓ:ℝ)*logScale X/K) =
      ((↑(M/(u*ℓ):ℕ):ℝ)*ℓ)*logScale X*(1/(K:ℝ)) by ring)) (by gcongr)
  · rw [sum_comm]
    apply le_trans _ (le_of_eq (show logScale X * (10000*(R:ℝ)^2*M*logScale X/ℓ) =
      M*logScale X*(10000*(R:ℝ)^2*logScale X/ℓ) by ring))
    apply le_trans _ (mul_le_mul_of_nonneg_right (sum_reciprocals (by omega : K ≤ 2*X+2))
      (by positivity : 0 ≤ 10000*(R:ℝ)^2*M*logScale X/ℓ))
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he (m : ℕ) : resAngle X u v j m = cellAngle X (j*u) m/v := by
      simp only [resAngle,cellAngle,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
      ring
    simp_rw [he]
    have hju := Nat.mul_le_mul hj' hu'
    apply (res_geom_sum hM hMX hs hℓ hw hw' hv
      ((Nat.mul_le_mul_right ℓ hju).trans hr)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hju)).trans hd) (Nat.mul_pos hj hu)).trans
    have hv₀ : (v:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast hv'
    gcongr


end Erdos470.Elementary
end
