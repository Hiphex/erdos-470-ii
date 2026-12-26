module

public import Weird470.ProdSharp
public import Weird470.ShortTarget

/-!
# Partitioning the small factors

All intervals are left-open and right-closed. Each coordinate is put in
one of 1000k fixed exponent intervals so the total width is below 0.001.
-/

@[expose] public section

open Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog

abbrev BoxIndex (k : ℕ) := Fin k → Fin (1000 * k)

def cut (δ : ℝ) (k j : ℕ) := δ + (j:ℝ) * ((0.4-δ)/(1000*k))

def lowerBox (δ : ℝ) {k : ℕ} (r : BoxIndex k) (i : Fin k) := cut δ k (r i).val
def upperBox (δ : ℝ) {k : ℕ} (r : BoxIndex k) (i : Fin k) := cut δ k ((r i).val+1)

variable {X k n : ℕ} {δ : ℝ}

private theorem cut_last (hk : 0 < k) (δ : ℝ) : cut δ k (1000*k) = 0.4 := by
  unfold cut
  push_cast
  rw [mul_div_cancel₀ _ (by positivity)]
  ring

private theorem cut_strict (hk : 0 < k) (hδ : δ ≤ 0.001) : StrictMono (cut δ k) := by
  have h : 0 < 0.4-δ := by linarith
  intro i j hij
  unfold cut
  exact add_lt_add_right (mul_lt_mul_of_pos_right
    (by exact_mod_cast hij) (by positivity)) _

theorem lowerBox_le (hk : 0 < k) (hδ : δ ≤ 0.001) (r : BoxIndex k) (i : Fin k) :
    δ ≤ lowerBox δ r i := by
  have h := (cut_strict hk hδ).monotone (Nat.zero_le (r i).val)
  simpa [lowerBox,cut] using h

theorem lowerBox_lt_upper (hk : 0 < k) (hδ : δ ≤ 0.001) (r : BoxIndex k) (i : Fin k) :
    lowerBox δ r i < upperBox δ r i :=
  cut_strict hk hδ (Nat.lt_succ_self _)

theorem upperBox_le (hk : 0 < k) (hδ : δ ≤ 0.001) (r : BoxIndex k) (i : Fin k) :
    upperBox δ r i ≤ 0.4 :=
  ((cut_strict hk hδ).monotone (Nat.succ_le_iff.mpr (r i).isLt)).trans_eq (cut_last hk δ)

theorem upperBox_sum (hk : 0 < k) (hδ : 0 < δ) (r : BoxIndex k)
    (h : (∑ i, lowerBox δ r i) < 0.998) : (∑ i, upperBox δ r i) ≤ 0.999 := by
  have heq (i : Fin k) :
      upperBox δ r i = lowerBox δ r i + ((0.4-δ)/(1000*k)) := by
    unfold upperBox lowerBox cut
    push_cast
    ring
  simp_rw [heq]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₁ : (k:ℝ) * ((0.4-δ)/(1000*k)) = (0.4-δ)/1000 := by field_simp
  linarith

theorem largeBox_three (hk : 0 < k) (hδ : δ ≤ 0.001) (r : BoxIndex k)
    (h : 0.998 ≤ ∑ i, lowerBox δ r i) : 3 ≤ k := by
  have h₁ : (∑ i, lowerBox δ r i) ≤ (k:ℝ)*0.4 := by
    simpa using sum_le_sum (s:=univ) fun i _ =>
      (lowerBox_lt_upper hk hδ r i).le.trans (upperBox_le hk hδ r i)
  by_contra hn
  have h₂ : (k:ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
  linarith

private theorem cut_band_exists (hk : 0 < k) (hn : n ∈ band X δ 0.4) :
    ∃ j : Fin (1000*k), n ∈ band X (cut δ k j.val) (cut δ k (j.val+1)) := by
  let U (j : ℕ) := ⌊(X:ℝ)^(cut δ k j)⌋₊
  have h₁ : U 0 < n := by simpa [U,cut] using (mem_Ioc.mp hn).1
  have h₂ : n ≤ U (1000*k) := by simpa [U,cut_last hk] using (mem_Ioc.mp hn).2
  have h : ∃ j, n ≤ U j := ⟨_, h₂⟩
  let j := Nat.find h
  have hj : n ≤ U j := Nat.find_spec h
  have hj' : j ≤ 1000*k := Nat.find_min' h h₂
  have hj₀ : 0 < j := by
    by_contra hn'
    rw [Nat.eq_zero_of_le_zero (not_lt.mp hn')] at hj
    exact h₁.not_ge hj
  have hmin : U (j-1) < n := not_le.mp (Nat.find_min h (show j-1 < j by omega))
  refine ⟨⟨j-1,by omega⟩, mem_Ioc.mpr ⟨hmin, ?_⟩⟩
  change n ≤ U (j-1+1)
  rwa [Nat.sub_add_cancel hj₀]

private theorem lower_cut_mono (hk : 0 < k) (hδ : δ ≤ 0.001) (hX : 1 ≤ (X:ℝ)) :
    Monotone (fun j => ⌊(X:ℝ) ^ (cut δ k j)⌋₊) :=
  fun _ _ hij => Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hX ((cut_strict hk hδ).monotone hij))

private theorem cut_band_unique (hk : 0 < k) (hδ : δ ≤ 0.001) (hX : 1 ≤ (X:ℝ))
    {i j : ℕ} (hi : n ∈ band X (cut δ k i) (cut δ k (i+1)))
    (hj : n ∈ band X (cut δ k j) (cut δ k (j+1))) : i = j := by
  have hm := lower_cut_mono hk hδ hX
  obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hj₁.not_ge (hi₂.trans (hm h)))
  · exact h
  · exact False.elim (hi₁.not_ge (hj₂.trans (hm h)))

theorem prodBox_partition (hk : 0 < k) (hδ : δ ≤ 0.001) (hX : 1 ≤ (X:ℝ))
    (F : (Fin k → ℕ) → ℂ) :
    (∑ v ∈ prodBox X (fun _ => δ) (fun _ => 0.4), F v) =
      ∑ r : BoxIndex k, ∑ v ∈ prodBox X (lowerBox δ r) (upperBox δ r), F v := by
  symm
  rw [sum_sigma' _ _ (fun _ v => F v)]
  refine sum_bij (fun p _ => p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have hv := (mem_sigma.mp hp).2
    apply mem_prodBox.mpr
    intro i
    have hn := mem_prodBox.mp hv i
    have h₁ := Real.rpow_le_rpow_of_exponent_le hX (lowerBox_le hk hδ p.1 i)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hX (upperBox_le hk hδ p.1 i)
    exact prod_mem_band_iff.mpr ⟨h₁.trans_lt (prod_mem_band_iff.mp hn).1,
      (prod_mem_band_iff.mp hn).2.trans h₂⟩
  · rintro ⟨r,v⟩ hp ⟨s,w⟩ hq heq
    change v = w at heq
    subst w
    have h₁ := mem_prodBox.mp (mem_sigma.mp hp).2
    have h₂ := mem_prodBox.mp (mem_sigma.mp hq).2
    have hrs : r = s := funext fun i =>
      Fin.ext (cut_band_unique hk hδ hX (h₁ i) (h₂ i))
    subst s
    rfl
  · intro v hv
    choose r hr using fun i => cut_band_exists hk (mem_prodBox.mp hv i)
    exact ⟨⟨r,v⟩,mem_sigma.mpr ⟨mem_univ _,mem_prodBox.mpr hr⟩,rfl⟩

def smallTuple (X : ℕ) (δ : ℝ) (k : ℕ) (F : ℕ → ℂ) : ℂ :=
  (log (X:ℝ):ℂ) * multilinear ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.4:ℝ)⌋₊ k F

theorem norm_smallTuple (hX : 1 ≤ X) (δ : ℝ) (k : ℕ) (F : ℕ → ℂ) :
    ‖smallTuple X δ (k+1) F‖ = smallFactors X δ k F := by
  rw [smallTuple, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (Real.log_nonneg (by exact_mod_cast hX))]
  rfl

theorem smallTuple_sub_mul (X : ℕ) (δ : ℝ) (k : ℕ) (F G : ℕ → ℂ) (c : ℂ) :
    smallTuple X δ k (fun n => F n - c * G n) =
      smallTuple X δ k F - c * smallTuple X δ k G := by
  simp only [smallTuple, multilinear, sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem smallTuple_mul (X : ℕ) (δ : ℝ) (k : ℕ) (F : ℕ → ℂ) (c : ℂ) :
    smallTuple X δ k (fun n => c * F n) = c * smallTuple X δ k F := by
  simp only [smallTuple, multilinear, ← Finset.mul_sum]
  ring

/-- All coordinates outside the rough set receive weight zero. -/
theorem smallTuple_full (hX : 1 ≤ (X:ℝ)) (hδ : 0 < δ) (k : ℕ) (F : ℕ → ℂ) :
    smallTuple X δ k F =
      (log (X:ℝ):ℂ) * ∑ v ∈ prodBox X (fun _ : Fin k => δ) (fun _ => 0.4),
        boxWeight X δ (fun _ _ => 1) v * F (∏ i, v i) := by
  let z := ⌊(X:ℝ)^δ⌋₊
  let M := ⌊(X:ℝ)^(0.4:ℝ)⌋₊
  let T := tapes z M (Fin k)
  let S := prodBox X (fun _ : Fin k => δ) (fun _ => 0.4)
  have hz : 1 ≤ z := Nat.le_floor (by simpa using Real.one_le_rpow hX hδ.le)
  have hTS : T ⊆ S := by
    intro v hv
    apply mem_prodBox.mpr
    intro i
    have hi := mem_tapes.mp hv i
    exact mem_Ioc.mpr ⟨choice_large hi,(mem_choices.mp hi).2.1⟩
  unfold smallTuple multilinear
  congr 1
  symm
  rw [← sum_subset hTS]
  · apply sum_congr rfl
    intro v hv
    have hr (i) : Rough ⌊(X:ℝ)^δ⌋₊ (v i) := (mem_choices.mp (mem_tapes.mp hv i)).2.2
    unfold boxWeight
    simp [rho, hr]
  · intro v hv hv'
    have h : boxWeight X δ (fun _ _ => 1) v = 0 := by
      by_contra hn
      apply hv'
      have hr := boxWeight_rough hn
      apply mem_tapes.mpr
      intro i
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_prodBox.mp hv i)
      exact mem_choices.mpr ⟨hz.trans_lt h₁,h₂,hr.of_dvd (dvd_prod_of_mem v (mem_univ i))⟩
    rw [h,zero_mul]

end Erdos470.Elementary.Transfer
end
