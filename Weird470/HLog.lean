module

public import Weird470.HHigher
public import Weird470.HDyadic

/-!
# Power savings for the logarithmic phase

The order of the derivative can change with the block and the frequency.
The induction uses overlapping ranges of validity on consecutive orders.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

theorem pow_eventually (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, C ≤ (X:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

theorem pow_dominates {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * (X:ℝ)^a ≤ (X:ℝ)^b := by
  filter_upwards [pow_eventually C (sub_pos.mpr hab),eventually_ge_atTop 1] with X h hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  rwa [← le_div_iff₀ (by positivity), ← Real.rpow_sub hx]

private theorem log_higher (k : ℕ) {v Y N W M : ℝ} (t : ℝ)
    (hN : 1 ≤ N) (hY : 1 ≤ Y) (hYN : Y ≤ N)
    (hW : 1 ≤ W) (hWM : W^(2^k) = M)
    (hlo : 3^(k+2) * M^2 ≤ Y) (hhi : ((k+1).factorial:ℝ) * (M^(k+1))^2 ≤ Y)
    (hl : Y*N^k ≤ v) (hu : v*Y ≤ N^(k+2))
    {i j : ℕ} (hi : N ≤ i) (hj : (j:ℝ) ≤ 3*N) :
    ‖∑ n ∈ Ico i j, phase ((-1:ℝ)^(k+1) * v * log (n:ℝ) + t*n)‖ ≤
      derivConst k (3^(k+2)) * (2*N) / W := by
  have hM : 1 ≤ M := hWM ▸ one_le_pow₀ hW
  have hm : 0 < M := by linarith
  have hn : 0 < N := by linarith
  have hy : 0 < Y := by linarith
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hl
  have hc : (1:ℝ) ≤ 3^(k+2) := one_le_pow₀ (by norm_num)
  have hf : (1:ℝ) ≤ (k+1).factorial := by exact_mod_cast Nat.factorial_pos (k+1)
  have hf' : (0:ℝ) < (k+1).factorial := by linarith
  let D := √(v * ((k+1).factorial:ℝ) / (3*N)^(k+2))
  have hd : 0 < D := by unfold D; positivity
  have he : D^2 = v * ((k+1).factorial:ℝ) / (3*N)^(k+2) := sq_sqrt (by positivity)
  have hMN : M ≤ N := (le_self_pow₀ hM (show (2:ℕ) ≠ 0 by decide)).trans
    ((le_mul_of_one_le_left (sq_nonneg M) hc).trans (hlo.trans hYN))
  have h₁ : M ≤ N*D := by
    rw [← sq_le_sq₀ hm.le (by positivity), mul_pow, he, mul_pow, ← mul_div_assoc,
      le_div_iff₀ (by positivity), pow_add N]
    calc
      _ = ((3:ℝ)^(k+2) * M^2) * N^k * N^2 := by ring
      _ ≤ Y * N^k * N^2 := by gcongr
      _ ≤ v * N^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg N)
      _ ≤ _ := (le_mul_of_one_le_right (show 0 ≤ v*N^2 by positivity) hf).trans_eq (by ring)
  have h₂ : D*M^(k+1) ≤ 1 := by
    rw [← sq_le_sq₀ (by positivity) zero_le_one, mul_pow, he, mul_pow, div_mul_eq_mul_div,
      one_pow, div_le_iff₀ (by positivity), one_mul]
    calc
      _ = v * (((k+1).factorial:ℝ) * (M^(k+1))^2) := by ring
      _ ≤ v*Y := mul_le_mul_of_nonneg_left hhi hv.le
      _ ≤ _ := hu.trans (le_mul_of_one_le_left (by positivity) hc)
  have h₃ : 3^(k+2) * D^2 = v * ((k+1).factorial:ℝ) / N^(k+2) := by
    rw [he, mul_pow]
    field_simp
  refine higher_derivative (f := fun x => (-1:ℝ)^(k+1)*v*log x + t*x)
    (C := 3^(k+2)) (D := D) (i := i) (j := j) k hM (show M ≤ 2*N by linarith) (by positivity) hW hWM.le
    hd (h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)) h₂ hi hj (by linarith) ?_
  rw [h₃, he]
  exact db_log k v t N (3*N) hv.le hn


theorem phase_sum_neg {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ‖∑ i ∈ s, phase (-f i)‖ = ‖∑ i ∈ s, phase (f i)‖ := by
  simp only [phase_neg, ← map_sum, Complex.norm_conj]

theorem log_sum_neg (s : Finset ℕ) (v t : ℝ) :
    ‖∑ i ∈ s, phase (-v * log (i:ℝ) + -t * i)‖ =
    ‖∑ i ∈ s, phase (v * log (i:ℝ) + t * i)‖ := by
  simpa only [neg_mul, neg_add] using phase_sum_neg s (fun i => v * log (i:ℝ) + t*i)

private theorem log_higher_sign (k : ℕ) {v Y N W M : ℝ} (t : ℝ)
    (hN : 1 ≤ N) (hY : 1 ≤ Y) (hYN : Y ≤ N)
    (hW : 1 ≤ W) (hWM : W^(2^k) = M)
    (hlo : 3^(k+2) * M^2 ≤ Y) (hhi : ((k+1).factorial:ℝ) * (M^(k+1))^2 ≤ Y)
    (hl : Y*N^k ≤ v) (hu : v*Y ≤ N^(k+2))
    {i j : ℕ} (hi : N ≤ i) (hj : (j:ℝ) ≤ 3*N) :
    ‖∑ n ∈ Ico i j, phase (v * log (n:ℝ) + t*n)‖ ≤
      derivConst k (3^(k+2)) * (2*N) / W := by
  have hs : ((-1:ℝ)^(k+1))^2 = 1 := by rw [← pow_mul, pow_mul']; simp
  rcases sq_eq_one_iff.mp hs with h | h
  · simpa only [h,one_mul] using log_higher k t hN hY hYN hW hWM hlo hhi hl hu hi hj
  · rw [← log_sum_neg _ v t]
    simpa only [h,neg_one_mul] using log_higher k (-t) hN hY hYN hW hWM hlo hhi hl hu hi hj


def LogSaved (X : ℕ) (N v κ : ℝ) : Prop :=
  ∀ (i j : ℕ), N ≤ i → (j:ℝ) ≤ 3*N → ∀ t : ℝ,
    ‖∑ n ∈ Ico i j, phase (v * log (n:ℝ) + t*n)‖ ≤ N / (X:ℝ)^κ

theorem LogSaved.mono {X : ℕ} {N v κ w : ℝ} (h : LogSaved X N v κ)
    (hx : (1:ℝ) ≤ X) (hn : 0 ≤ N) (hw : w ≤ κ) : LogSaved X N v w := by
  have hp : 0 < (X:ℝ) := by linarith
  exact fun i j hi hj t => (h i j hi hj t).trans (div_le_div_of_nonneg_left hn
    (by positivity) (rpow_le_rpow_of_exponent_le hx hw))

theorem LogSaved.of_abs {X : ℕ} {N v κ : ℝ} (h : LogSaved X N |v| κ) : LogSaved X N v κ := by
  intro i j hi hj t
  rcases le_total 0 v with hv | hv
  · simpa only [abs_of_nonneg hv] using h i j hi hj t
  · rw [← log_sum_neg _ v t]
    simpa only [abs_of_nonpos hv] using h i j hi hj (-t)

private theorem log_order (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℕ in atTop, ∀ N v : ℝ, (X:ℝ)^α ≤ N →
      (X:ℝ)^α*N^k ≤ v → v*(X:ℝ)^α ≤ N^(k+2) → LogSaved X N v κ := by
  let κ := α / (8 * ((k:ℝ)+1) * 2^k)
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ,hk,?_⟩
  filter_upwards [pow_eventually (3^(k+2)) (half_pos hα),
    pow_eventually ((k+1).factorial:ℝ) (half_pos hα),
    pow_eventually (2 * derivConst k (3^(k+2))) hk,
    eventually_ge_atTop 1] with X hl hu hc hx
  have hx₁ : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hxp : 0 < (X:ℝ) := by linarith
  let W := (X:ℝ)^(2*κ)
  let M := W^(2^k)
  have hw : 1 ≤ W := one_le_rpow hx₁ (by positivity)
  have hm : 1 ≤ M := one_le_pow₀ hw
  have he : (M^(k+1))^2 = (X:ℝ)^(α/2) := by
    unfold M W
    rw [← rpow_mul_natCast hxp.le, ← rpow_mul_natCast hxp.le, ← rpow_mul_natCast hxp.le]
    congr 1
    push_cast
    unfold κ
    field_simp
    ring
  have hm₂ : M^2 ≤ (X:ℝ)^(α/2) := by
    rw [← he]
    exact pow_le_pow_left₀ (by linarith) (le_self_pow₀ hm (by omega)) _
  have he' : (X:ℝ)^(α/2) * (X:ℝ)^(α/2) = (X:ℝ)^α := by
    rw [← rpow_add hxp, add_halves]
  have hlo : 3^(k+2) * M^2 ≤ (X:ℝ)^α :=
    (mul_le_mul hl hm₂ (sq_nonneg _) (by positivity)).trans_eq he'
  have hhi : ((k+1).factorial:ℝ) * (M^(k+1))^2 ≤ (X:ℝ)^α :=
    (mul_le_mul hu he.le (sq_nonneg _) (by positivity)).trans_eq he'
  intro N v hN hv hv' i j hi hj t
  have hy := one_le_rpow hx₁ hα.le
  have hn := hy.trans hN
  refine (log_higher_sign k t hn hy hN hw (show W^(2^k) = M by rfl)
    hlo hhi hv hv' hi hj).trans ?_
  have hw' : W = (X:ℝ)^κ * (X:ℝ)^κ := by unfold W; rw [two_mul, rpow_add hxp]
  rw [hw', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hc
    (show 0 ≤ N * (X:ℝ)^κ from mul_nonneg (by linarith) (by positivity))]


private theorem log_orders (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℕ in atTop, ∀ N v : ℝ, ((X:ℝ)^α)^2 ≤ N →
      (X:ℝ)^α ≤ v → v*(X:ℝ)^α ≤ N^(k+2) → LogSaved X N v κ := by
  induction k with
  | zero =>
    obtain ⟨κ,hκ,h⟩ := log_order 0 hα
    refine ⟨κ,hκ,?_⟩
    filter_upwards [h,eventually_ge_atTop 1] with X h hx
    intro N v hN hv hv'
    have hy := one_le_rpow (show (1:ℝ) ≤ X by exact_mod_cast hx) hα.le
    exact h N v ((le_self_pow₀ hy (by decide : (2:ℕ) ≠ 0)).trans hN)
      (by simpa using hv) hv'
  | succ k ih =>
    obtain ⟨κ,hκ,h⟩ := log_order (k+1) hα
    obtain ⟨w,hw,h'⟩ := ih
    refine ⟨min κ w, lt_min hκ hw, ?_⟩
    filter_upwards [h,h',eventually_ge_atTop 1] with X h h' hx
    intro N v hN hv hv'
    have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
    have hy := one_le_rpow hx' hα.le
    have hN' := (le_self_pow₀ hy (by decide : (2:ℕ) ≠ 0)).trans hN
    have hn : 0 ≤ N := by linarith
    rcases le_total (v*(X:ℝ)^α) (N^(k+2)) with hsmall | hlarge
    · exact (h' N v hN hv hsmall).mono hx' hn (min_le_right _ _)
    have h₁ : (X:ℝ)^α * N^(k+1) ≤ v := by
      apply (mul_le_mul_iff_left₀ (by linarith : 0 < (X:ℝ)^α)).mp
      calc
        _ = N^(k+1) * ((X:ℝ)^α)^2 := by ring
        _ ≤ N^(k+1)*N := mul_le_mul_of_nonneg_left hN (by positivity)
        _ = N^(k+2) := (pow_succ _ _).symm
        _ ≤ _ := hlarge
    exact (h N v hN' h₁ hv').mono hx' hn (min_le_left _ _)

/-- The power saving (7) with an arbitrary additive twist. -/
theorem log_saved {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℕ in atTop, ∀ N v : ℝ, (X:ℝ)^a ≤ N →
      (X:ℝ)^b ≤ |v| → |v| ≤ (X:ℝ)^C → LogSaved X N v κ := by
  let α := min b (a/2)
  have hα : 0 < α := lt_min hb (half_pos ha)
  obtain ⟨k,hk⟩ := exists_nat_gt ((C+α)/a)
  obtain ⟨κ,hκ,h⟩ := log_orders k hα
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X h hx
  intro N v hN hv hv'
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  apply LogSaved.of_abs
  apply h N |v|
  · rw [← rpow_mul_natCast hp.le]
    exact (rpow_le_rpow_of_exponent_le hx'
      (by norm_num; linarith [show α ≤ a/2 from min_le_right _ _])).trans hN
  · exact (rpow_le_rpow_of_exponent_le hx' (show α ≤ b from min_le_left _ _)).trans hv
  · calc
      _ ≤ (X:ℝ)^C * (X:ℝ)^α := mul_le_mul_of_nonneg_right hv' (by positivity)
      _ = (X:ℝ)^(C+α) := (rpow_add hp _ _).symm
      _ ≤ (X:ℝ)^(a*((k+2:ℕ):ℝ)) := rpow_le_rpow_of_exponent_le hx' (by
        push_cast
        linarith [(div_lt_iff₀ ha).mp hk])
      _ = ((X:ℝ)^a)^(k+2) := rpow_mul_natCast hp.le _ _
      _ ≤ N^(k+2) := pow_le_pow_left₀ (by positivity) hN _

end Erdos470.Elementary
end
