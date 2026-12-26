module

public import Weird470.SmallFinite

/-!
# Scales for the first-crossing decomposition

Use U = floor(X^(1/3+2e)) and A = floor(X^(1/3-5e)). A product
outside the band cannot reach the support when its prefix before
the marked position and its suffix both have product at most U.
The majorant level is floor(X^(e/2000)).
-/

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog PrimeReduction.Lattice
open scoped Classical
namespace Small
variable {X H U A N K z k r : ℕ} {δ e E L : ℝ} {g : ℕ → ℝ}


lemma floor_above {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^a ≤ (⌊(X:ℝ)^b⌋₊:ℝ) := by
  filter_upwards [ev_smaller hab 2,ev_pow_one] with X h hx
  linarith only [one_le_rpow hx.le ha,Nat.lt_floor_add_one ((X:ℝ)^b),h]

lemma floor_level {κ : ℝ} (hκ : 0 < κ) (T : ℕ) :
    ∀ᶠ X : ℕ in atTop, T ≤ ⌊(X:ℝ)^κ⌋₊ ∧ logScale X ≤ (⌊(X:ℝ)^κ⌋₊:ℝ) := by
  have hp : 0 < κ/4 := by positivity
  filter_upwards [floor_above (by positivity : 0 ≤ κ/2) (by linarith : κ/2 < κ),
    ev_smaller (by linarith : κ/4 < κ/2) 5,ev_log_pow hp,ev_pow hκ T,ev_pow_one,
    ev_log 1] with X h₁ h₂ h₃ ht hx hw
  refine ⟨Nat.le_floor ht,?_⟩
  have he := log_le_log (by positivity : 0 < 2*(X:ℝ)+2)
    (by linarith : 2*(X:ℝ)+2 ≤ 4*X)
  rw [log_mul (by norm_num) (by positivity)] at he
  unfold logScale
  linarith only [hw,he,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),h₁,h₂,h₃]

lemma ev_range (he : 0 < e) (T : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H, onScale X H e →
      BilinearRange X (3*H) ⌊(X:ℝ)^(1/3+2*e)⌋₊ ⌊(X:ℝ)^(e/2000)⌋₊ T := by
  filter_upwards [eventually_ge_atTop 3,ev_pow_one,
    floor_level (by positivity : 0 < e/2000) T,
    floor_above (by positivity : 0 ≤ 1/3+3*e/2) (by linarith : 1/3+3*e/2 < 1/3+2*e),
    ev_smaller (by linarith : 2/3-e/2 < 1) 6,
    ev_smaller (by linarith : e/4 + (2/3-e/2)*3 < 2) 27] with X hx' hx ht hu hs hc
  intro H hH
  have hh : 6*(H:ℝ) ≤ X := by
    rw [Real.rpow_one] at hs
    exact (mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ) ≤ 6)).trans hs
  have hr : ((⌊(X:ℝ)^(e/2000)⌋₊:ℝ))^500 ≤ (X:ℝ)^(e/4) := by
    apply (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _).trans
    rw [pow_cast (by positivity)]
    exact rpow_le_rpow_of_exponent_le hx.le (by push_cast; linarith)
  refine ⟨hx',?_,ht.1,ht.2,?_,?_⟩
  · rw [← Nat.mul_assoc]
    exact_mod_cast hh
  · have h : ((⌊(X:ℝ)^(e/2000)⌋₊:ℝ))^500*X ≤
        (⌊(X:ℝ)^(1/3+2*e)⌋₊:ℝ)*(H:ℝ) := by
      refine (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg X)).trans
        (le_trans ?_ (mul_le_mul hu hH.1 (by positivity) (by positivity)))
      rw [← Real.rpow_add (by positivity),← Real.rpow_add_one (by positivity : (X:ℝ) ≠ 0)]
      exact rpow_le_rpow_of_exponent_le hx.le (by linarith)
    rw [← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul] at h
    exact (Nat.cast_le.mp h).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left H (by decide)))
  · have h : ((⌊(X:ℝ)^(e/2000)⌋₊:ℝ))^500*(3*(H:ℝ))^3 ≤ (X:ℝ)^2 := by
      calc
        _ ≤ (X:ℝ)^(e/4)*(3*(X:ℝ)^(2/3-e/2))^3 := by
          have := hH.2
          gcongr
        _ = 27*(X:ℝ)^(e/4+(2/3-e/2)*3) := by
          rw [mul_pow,pow_cast (by positivity : 0 ≤ (X:ℝ)),Real.rpow_add (by positivity)]
          push_cast
          ring
        _ ≤ _ := by simpa using hc
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    exact h


lemma ev_bounds (he : 0 < e) (he' : e ≤ 0.001)
    (hδ : 0 < δ) (hδ' : δ ≤ 0.001) (hK : 1 ≤ K) (hnum : (K:ℝ)*δ = 2) :
    ∀ᶠ X : ℕ in atTop, ∀ H, onScale X H e → 2*(3*H) ≤ X →
      Bounds X H K ⌊(X:ℝ)^(1/3+2*e)⌋₊ ⌊(X:ℝ)^(1/3-5*e)⌋₊
        ⌊(X:ℝ)^(0.64:ℝ)⌋₊ δ e := by
  filter_upwards [eventually_ge_atTop 2,ev_pow_one,ev_log (1/e),
    floor_above (by linarith : 0 ≤ 1/3-6*e) (by linarith : 1/3-6*e < 1/3-5*e),
    ev_smaller (by linarith : 1/3+2*e+0.64 < 1) 3,
    ev_smaller (by linarith : 1/3-5*e+(1/3+2*e)+(1/3+2*e) < 1) 3]
    with X hX hx hw ha hs ht
  intro H hH hsep
  have hh : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hH.1
  have hu := Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^(1/3+2*e))
  have hminor {n : ℕ} (hn : 3*(n:ℝ) ≤ X) : n < X-3*H := by
    have hn' : 3*n ≤ X := by exact_mod_cast hn
    omega
  rw [Real.rpow_one] at hs ht
  refine ⟨hX,Nat.cast_pos.mp hh,hδ,?_,?_,?_,?_,hminor ?_,hminor ?_,?_,?_,?_,ha,hu⟩
  · rw [div_le_iff₀ he,mul_comm] at hw
    exact hw
  · refine lt_of_le_of_lt ?_ (floor_pow_lower hx hK hnum)
    exact (show X+3*H ≤ 2*X by omega).trans (by rw [sq]; gcongr)
  · exact Nat.floor_pos.mpr (one_le_rpow hx.le (by positivity))
  · exact Nat.floor_mono (rpow_le_rpow_of_exponent_le hx.le (by linarith))
  · rw [Nat.cast_mul]
    rw [Real.rpow_add (by positivity)] at hs
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hu
      (Nat.floor_le (by positivity)) (by positivity) (by positivity)) (by norm_num)) hs
  · rw [Nat.cast_mul,Nat.cast_mul]
    rw [Real.rpow_add (by positivity),Real.rpow_add (by positivity)] at ht
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul (Nat.floor_le (by positivity)) hu (by positivity) (by positivity))
        hu (by positivity) (by positivity)) (by norm_num)) ht
  · apply le_trans _ hH.1
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [← Real.rpow_add (by positivity)]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith)
  · exact (rpow_le_rpow_of_exponent_le hx.le (by linarith : 4*δ ≤ 1/3-6*e)).trans ha
  · exact Nat.floor_mono (rpow_le_rpow_of_exponent_le hx.le (by linarith))


end Small
end Erdos470.Elementary.Transfer
end
