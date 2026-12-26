import GeometricAverage

/-!
# Spacing of the lattice-cell phases

For cell start m, the progression step for mode j is j floor(X/m)/m.
Its replacement j X/m² is monotone and separated, and the rounding
error is within the permitted tolerance for the geometric average.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice

variable {X M m n c i j K ℓ : ℕ}

def cellStart (M ℓ c : ℕ) := M + c*ℓ

def cellAngle (X j m : ℕ) : ℝ := (j:ℝ) * (↑(X/m:ℕ):ℝ) / m

theorem cellStart_bounds (hc : c ∈ range (M/ℓ)) :
    M ≤ cellStart M ℓ c ∧ cellStart M ℓ c + ℓ ≤ 2*M := by
  have hl : c+1 ≤ M/ℓ := mem_range.mp hc
  have ht := (Nat.mul_le_mul_right ℓ hl).trans (Nat.div_mul_le_self M ℓ)
  rw [Nat.add_mul, Nat.one_mul] at ht
  unfold cellStart
  omega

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

theorem cell_geom_sum (hM : 1 ≤ M) (hMX : M ≤ X) (hs : M^2 ≤ 2*X)
    (hℓ : 1 ≤ ℓ) (hw : 2*ℓ ≤ M) (hr : j*ℓ ≤ M) (hd : j*X*ℓ^2 ≤ M^3)
    (hj : 1 ≤ j) :
    (∑ c ∈ range (M/ℓ), geom ℓ (cellAngle X j (cellStart M ℓ c))) ≤
      10000 * (M:ℝ)*logScale X/ℓ := by
  let P := (j:ℝ)*X/(M:ℝ)^2
  let d := (j:ℝ)*X*ℓ/(8*(M:ℝ)^3)
  let f (c : ℕ) := (j:ℝ)*X/(cellStart M ℓ c:ℝ)^2
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hx : (0:ℝ) < X := by exact_mod_cast (hM.trans hMX)
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hd' : 0 < d := by unfold d; positivity
  have hP : 1/2 ≤ P := by
    unfold P
    rw [le_div_iff₀ (by positivity)]
    have hu : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    nlinarith [show (M:ℝ)^2 ≤ 2*X by exact_mod_cast hs]
  have hdℓ : (ℓ:ℝ)*d ≤ 1 := by
    unfold d
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [show (j:ℝ)*X*ℓ^2 ≤ (M:ℝ)^3 by exact_mod_cast hd,
      show 0 ≤ (M:ℝ)^3 by positivity]
  have hf (c : ℕ) (hc : c ∈ range (M/ℓ)) : 0 ≤ f c ∧ f c ≤ P := by
    unfold f P
    refine ⟨by positivity, ?_⟩
    have := (cellStart_bounds hc).1
    gcongr
  have hsep (i : ℕ) (hi : i ∈ range (M/ℓ)) (k : ℕ) (hk : k ∈ range (M/ℓ))
      (hik : i < k) : f k + d ≤ f i := by
    apply slope_distance hM (cellStart_bounds hi).1
    · have := (cellStart_bounds hk).2
      omega
    · have ht := Nat.mul_le_mul_right ℓ (show i+1 ≤ k from hik)
      rw [Nat.add_mul, Nat.one_mul] at ht
      unfold cellStart
      omega
  have hy (c : ℕ) (hc : c ∈ range (M/ℓ)) : |cellAngle X j (cellStart M ℓ c) - f c| ≤ 1/(ℓ:ℝ) :=
    slope_error hℓ (hr.trans (cellStart_bounds hc).1) (hM.trans (cellStart_bounds hc).1) X
  apply (geom_perturbed hℓ (by omega : ℓ ≤ 2*X+2) hd' hP hdℓ hf hsep hy).trans
  have he : 100 * P / d = 800*(M:ℝ)/ℓ := by unfold P d; field_simp; ring
  rw [he, div_mul_eq_mul_div]
  have := logScale_pos X
  gcongr
  norm_num

#print axioms cell_geom_sum



def progressionLoss (X ℓ K m : ℕ) :=
  (ℓ:ℝ)*logScale X/K + ∑ j ∈ Icc 1 K, (j:ℝ)⁻¹ * geom ℓ (cellAngle X j m)

theorem progressionLoss_nonneg (X ℓ K m : ℕ) : 0 ≤ progressionLoss X ℓ K m := by
  have := logScale_pos X
  exact add_nonneg (by positivity)
    (sum_nonneg fun _ _ => mul_nonneg (by positivity) (geom_nonneg _ _))

theorem progressionLoss_sum (hM : 1 ≤ M) (hMX : M ≤ X) (hs : M^2 ≤ 2*X)
    (hℓ : 1 ≤ ℓ) (hw : 2*ℓ ≤ M) (hb : 2*K ≤ M) (hr : K*ℓ ≤ M) (hd : K*X*ℓ^2 ≤ M^3) :
    (∑ c ∈ range (M/ℓ), progressionLoss X ℓ K (cellStart M ℓ c)) ≤
      M*logScale X * ((1:ℝ)/K + 10000*logScale X/ℓ) := by
  have hlog := logScale_pos X
  simp only [progressionLoss, sum_add_distrib, sum_const, nsmul_eq_mul, card_range]
  rw [mul_add]
  apply add_le_add
  · have he : (↑(M/ℓ:ℕ):ℝ)*ℓ ≤ M := by exact_mod_cast Nat.div_mul_le_self M ℓ
    exact le_trans (le_of_eq (show (↑(M/ℓ:ℕ):ℝ)*((ℓ:ℝ)*logScale X/K) =
      ((↑(M/ℓ:ℕ):ℝ)*ℓ)*logScale X*(1/(K:ℝ)) by ring)) (by gcongr)
  · rw [sum_comm]
    apply le_trans _ (le_of_eq (show logScale X * (10000*(M:ℝ)*logScale X/ℓ) =
      M*logScale X*(10000*logScale X/ℓ) by ring))
    apply le_trans _ (mul_le_mul_of_nonneg_right (sum_reciprocals (by omega : K ≤ 2*X+2))
      (by positivity : 0 ≤ 10000*(M:ℝ)*logScale X/ℓ))
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact cell_geom_sum hM hMX hs hℓ hw
      ((Nat.mul_le_mul_right ℓ hj').trans hr)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj')).trans hd) hj

#print axioms progressionLoss_sum

end PrimeReduction.Lattice
end
