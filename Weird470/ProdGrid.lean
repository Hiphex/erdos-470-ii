module

public import Weird470.ProdBox
public import Weird470.ProdRanks

/-!
# Elementary bounds for the finite frequency grid
-/

@[expose] public section

open Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {X n : ℕ} {a b δ θ : ℝ} {i j : ℤ}

theorem prodGrid_card (X : ℕ) (δ : ℝ) :
    (prodGrid X δ).card = 2 * gridRadius X δ + 1 := by
  rw [prodGrid, Int.card_Icc]
  omega

theorem prodGrid_pos (X : ℕ) (δ : ℝ) : 0 < (prodGrid X δ).card := by
  rw [prodGrid_card]
  omega

theorem prodGrid_mem {i : ℤ} :
    i ∈ prodGrid X δ ↔ -(gridRadius X δ : ℤ) ≤ i ∧ i ≤ (gridRadius X δ : ℤ) :=
  mem_Icc

theorem prodGrid_size (hQ : 0 < gridScale X δ) :
    ((prodGrid X δ).card : ℝ) ≤ gridScale X δ * (X:ℝ)^(0.34:ℝ) + 1 := by
  have hr : (gridRadius X δ : ℝ) ≤ gridScale X δ * (X:ℝ)^(0.34:ℝ) / 3 :=
    Nat.floor_le (by positivity)
  rw [prodGrid_card]
  push_cast
  linarith [show (0:ℝ) ≤ gridRadius X δ by positivity]

theorem gridArg_abs (hQ : 0 < gridScale X δ) (hi : i ∈ prodGrid X δ) :
    |gridArg X δ θ i - θ| ≤ (X:ℝ)^(0.34:ℝ) / 3 := by
  obtain ⟨hi₁, hi₂⟩ := prodGrid_mem.mp hi
  have hi' : |(i:ℝ)| ≤ (gridRadius X δ : ℝ) :=
    abs_le.mpr ⟨by exact_mod_cast hi₁, by exact_mod_cast hi₂⟩
  rw [gridArg, add_sub_cancel_left, abs_div, abs_of_pos hQ, div_le_iff₀ hQ,
    div_mul_eq_mul_div, mul_comm _ (gridScale X δ)]
  exact hi'.trans (Nat.floor_le (by positivity))

theorem gridArg_diameter (hQ : 0 < gridScale X δ) (hi : i ∈ prodGrid X δ)
    (hj : j ∈ prodGrid X δ) :
    |gridArg X δ θ i - gridArg X δ θ j| ≤ (X:ℝ)^(0.34:ℝ) := by
  have ht : 0 ≤ (X:ℝ)^(0.34:ℝ) := by positivity
  exact (abs_sub_le _ θ _).trans (by
    rw [abs_sub_comm θ]
    linarith [gridArg_abs (θ:=θ) hQ hi, gridArg_abs (θ:=θ) hQ hj])

theorem gridArg_sub (X : ℕ) (δ θ : ℝ) (i j : ℤ) :
    gridArg X δ θ i - gridArg X δ θ j = ((i:ℝ) - j) / gridScale X δ := by
  unfold gridArg
  ring

theorem sum_inv_Icc (m : ℕ) :
    (∑ n ∈ Icc 1 m, (n:ℝ)⁻¹) ≤ 1 + log (m:ℝ) := by
  have h := harmonic_le_one_add_log m
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

theorem sum_inv_injection {ι : Type} {S : Finset ι} {m : ℕ} (f : ι → ℕ)
    (hf : Set.InjOn f ↑S) (hm : ∀ i ∈ S, f i ∈ Icc 1 m) :
    (∑ i ∈ S, (f i:ℝ)⁻¹) ≤ 1 + log (m:ℝ) := by
  rw [← sum_image (f:=fun n : ℕ => (n:ℝ)⁻¹) hf]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans (sum_inv_Icc _)
  exact image_subset_iff.mpr hm

theorem prod_band_harmonic (hX : 1 ≤ (X:ℝ)) (hb : 0 ≤ b) :
    (∑ n ∈ band X a b, (n:ℝ)⁻¹) ≤ 1 + b * log (X:ℝ) := by
  let m := ⌊(X:ℝ)^b⌋₊
  have hx : 0 < (X:ℝ) := by linarith
  have hm : 1 ≤ m := Nat.le_floor (by simpa using Real.one_le_rpow hX hb)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsub : band X a b ⊆ Icc 1 m := fun n hn =>
    mem_Icc.mpr ⟨prod_band_pos hn, (mem_Ioc.mp hn).2⟩
  have hl : log (m:ℝ) ≤ b * log (X:ℝ) :=
    (Real.log_le_log hm' (Nat.floor_le (by positivity))).trans_eq (Real.log_rpow hx b)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((sum_inv_Icc _).trans (by linarith))

theorem prod_band_inv_sub (hX : 1 ≤ (X:ℝ)) (hb : 0 ≤ b) (k : ℕ) :
    (∑ n ∈ band X a b, ((n-k:ℕ):ℝ)⁻¹) ≤ 1 + b * log (X:ℝ) := by
  let m := ⌊(X:ℝ)^b⌋₊
  have hx : 0 < (X:ℝ) := by linarith
  have hm : 1 ≤ m := Nat.le_floor (by simpa using Real.one_le_rpow hX hb)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hl : log (m:ℝ) ≤ b * log (X:ℝ) :=
    (Real.log_le_log hm' (Nat.floor_le (by positivity))).trans_eq (Real.log_rpow hx b)
  let S := (band X a b).filter fun n => k < n
  have hinj : Set.InjOn (fun n => n-k) ↑S := by
    intro n hn j hj h
    have hn' := (mem_filter.mp hn).2
    have hj' := (mem_filter.mp hj).2
    dsimp at h
    omega
  have hmaps (n : ℕ) (hn : n ∈ S) : n-k ∈ Icc 1 m := by
    obtain ⟨hn, hk⟩ := mem_filter.mp hn
    have hn' : n ≤ m := (mem_Ioc.mp hn).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum : (∑ n ∈ band X a b, ((n-k:ℕ):ℝ)⁻¹) =
      ∑ n ∈ S, ((n-k:ℕ):ℝ)⁻¹ := by
    rw [show S = _ from rfl, sum_filter]
    apply sum_congr rfl
    intro n _
    split
    · rfl
    · rename_i h
      simp [Nat.sub_eq_zero_of_le (not_lt.mp h)]
  rw [hsum]
  exact (sum_inv_injection (fun n => n-k) hinj hmaps).trans (by linarith)

theorem prod_sum_int_range {M : Type} [AddCommMonoid M] (a b : ℤ) (f : ℤ → M) :
    (∑ i ∈ Icc a b, f i) = ∑ i ∈ range (b+1-a).toNat, f (a+i) := by
  apply sum_bij' (fun i _ => (i-a).toNat) (fun i _ => a+i)
  · intro i hi
    rw [mem_Icc] at hi
    rw [mem_range]
    omega
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro i hi
    rw [mem_Icc] at hi
    omega
  · intro i hi
    omega
  · intro i hi
    rw [mem_Icc] at hi
    congr 1
    omega

theorem prod_geometric_id (a b : ℤ) (x : ℝ) :
    (∑ i ∈ Icc a b, phase ((i:ℝ) * x)) * (phase x - 1) =
      phase (((a:ℝ)+(b+1-a).toNat) * x) - phase ((a:ℝ)*x) := by
  rw [prod_sum_int_range, Finset.sum_mul]
  convert Finset.sum_range_sub (fun n : ℕ => phase (((a:ℝ)+n)*x)) (b+1-a).toNat using 1
  · apply sum_congr rfl
    intro n hn
    push_cast
    rw [mul_sub, mul_one, ← phase_add]
    congr 2
    ring
  · simp

theorem prod_geometric_le (a b : ℤ) {x : ℝ} (hx : 0 < |x|) (hx' : |x| ≤ 1/2) :
    ‖∑ i ∈ Icc a b, phase ((i:ℝ) * x)‖ ≤ 1 / |x| := by
  let z := ∑ i ∈ Icc a b, phase ((i:ℝ) * x)
  have h : ‖z‖ * ‖phase x-1‖ ≤ 2 := by
    rw [← norm_mul]
    unfold z
    rw [prod_geometric_id]
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  rw [le_div_iff₀ hx]
  change ‖z‖ * |x| ≤ 1
  nlinarith [mul_le_mul_of_nonneg_left (le_norm_phase_sub_one hx') (norm_nonneg z)]

theorem prod_geometric_sum (X : ℕ) {δ : ℝ} (hQ : 0 < gridScale X δ) (θ : ℝ)
    {d : ℝ} (hd : 0 < |d|) (hd' : |d| ≤ gridScale X δ / 2) :
    ‖∑ j ∈ prodGrid X δ, phase (gridArg X δ θ j * d)‖ ≤ gridScale X δ / |d| := by
  let Q := gridScale X δ
  have hx : 0 < |d/Q| := by rw [abs_div, abs_of_pos hQ]; exact div_pos hd hQ
  have hx' : |d/Q| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
    linarith
  have heq : ∀ j : ℤ, phase (gridArg X δ θ j * d) =
      phase (θ*d) * phase ((j:ℝ) * (d/Q)) := by
    intro j
    rw [← phase_add, gridArg]
    unfold Q
    congr 1
    ring
  simp_rw [heq]
  rw [← Finset.mul_sum, norm_mul, norm_phase, one_mul]
  exact (prod_geometric_le _ _ hx hx').trans_eq
    (by rw [abs_div, abs_of_pos hQ, one_div, inv_div])

theorem sum_inv_toNat {S : Finset ℤ} (d : ℤ → ℤ) (hinj : Function.Injective d)
    (m : ℕ) (hm : ∀ i ∈ S, d i ≤ m) :
    (∑ i ∈ S, ((d i).toNat : ℝ)⁻¹) ≤ 1 + log (m:ℝ) := by
  let T := S.filter fun i => 0 < d i
  have h₁ : Set.InjOn (fun i => (d i).toNat) ↑T := by
    intro i hi j hj h
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    apply hinj
    dsimp at h
    omega
  have h₂ (i : ℤ) (hi : i ∈ T) : (d i).toNat ∈ Icc 1 m := by
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    have := hm i hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  apply le_trans _ (sum_inv_injection (fun i => (d i).toNat) h₁ h₂)
  unfold T
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · rename_i h
    simp [Int.toNat_of_nonpos (not_lt.mp h)]

private theorem sum_grid_row_piece {Q : ℝ} (hQ : 0 < Q) {i j : ℤ} (hij : j < i) :
    (1 + |((i:ℝ) - j)/Q|)⁻¹ ≤ Q * ((i-j).toNat:ℝ)⁻¹ := by
  have hij' : (j:ℝ) < i := by exact_mod_cast hij
  rw [abs_div, abs_of_pos hQ, abs_of_pos (sub_pos.mpr hij'),
    ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub,
    ← div_eq_mul_inv, ← inv_div ((i:ℝ) - j) Q]
  exact inv_anti₀ (div_pos (sub_pos.mpr hij') hQ) (le_add_of_nonneg_left zero_le_one)

private theorem grid_row_piece {Q : ℝ} (hQ : 0 < Q) (i j : ℤ) :
    (1 + |((i:ℝ) - j)/Q|)⁻¹ ≤
      (if i = j then 1 else 0) +
        Q * (((i-j).toNat:ℝ)⁻¹ + ((j-i).toNat:ℝ)⁻¹) := by
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_right h.ne, zero_add, Int.toNat_of_nonpos (by omega), Nat.cast_zero, inv_zero,
      zero_add, abs_div, abs_sub_comm, ← abs_div]
    exact sum_grid_row_piece hQ h
  · simp [h]
  · rw [ite_eq_right h.ne', zero_add, Int.toNat_of_nonpos (z := j - i) (by omega),
      Nat.cast_zero, inv_zero, add_zero]
    exact sum_grid_row_piece hQ h

theorem prod_grid_row (hQ : 0 < gridScale X δ) {S : Finset ℤ} (hS : S ⊆ prodGrid X δ)
    (hi : i ∈ S) :
    (∑ j ∈ S, (1 + |gridArg X δ θ i - gridArg X δ θ j|)⁻¹) ≤
      1 + 2 * gridScale X δ * (1 + log ((prodGrid X δ).card:ℝ)) := by
  have hi' := prodGrid_mem.mp (hS hi)
  let m := (prodGrid X δ).card
  have hleft : ∀ j ∈ S, i-j ≤ (m:ℤ) := by
    intro j hj
    have hj' := prodGrid_mem.mp (hS hj)
    unfold m
    rw [prodGrid_card]
    omega
  have hright : ∀ j ∈ S, j-i ≤ (m:ℤ) := by
    intro j hj
    have hj' := prodGrid_mem.mp (hS hj)
    unfold m
    rw [prodGrid_card]
    omega
  have h₁ := sum_inv_toNat (S:=S) (fun j => i-j) (by intro a b h; dsimp at h; omega) m hleft
  have h₂ := sum_inv_toNat (S:=S) (fun j => j-i) (by intro a b h; dsimp at h; omega) m hright
  simp_rw [gridArg_sub]
  apply (sum_le_sum (s:=S) (fun j _ => grid_row_piece hQ i j)).trans
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left hi, ← Finset.mul_sum, sum_add_distrib]
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hQ.le
  unfold m at h₃
  linarith

end Erdos470.Elementary
end
