module

public import Weird470.VarianceTarget

/-!
# Admissible scales for local prime pairs

Every H in the power range in LocalVariance satisfies the numerical
window conditions for large X. Dividing the largest scale successively
by four gives a family of disjoint first-prime ranges of cardinality
at least e log(X)/16.
-/

@[expose] public section

open Filter Real Finset
open Erdos470.Smoothing
noncomputable section
namespace Erdos470.Elementary.Transfer
namespace Abundance

variable {X H A B y w i j p q : ℕ} {e C : ℝ} {k : ℕ → ℝ}


structure Sizes (X H A : ℕ) : Prop where
  x : 1 < (X:ℝ)
  h_pos : 0 < H
  short : 10000*H ≤ X
  long : X ≤ H*H
  cubic : 2700*(H*H*H) ≤ X*X
  a1 : 1000*H*A ≤ X
  a2 : X < 1000*H*(A+1)

lemma Sizes.width (s : Sizes X H A) : A ≤ H := by
  have hh := s.h_pos
  by_contra! h
  have ha := s.a1.trans s.long
  have hb := Nat.mul_lt_mul_of_pos_left h hh
  rw [mul_assoc] at ha
  omega

lemma ev_sizes (he : 0 < e) (he' : e ≤ 0.001) :
    ∀ᶠ X : ℕ in atTop, ∀ H, onScale X H e → Sizes X H (width X H) := by
  filter_upwards [ev_pow_one,ev_smaller (by linarith : 2/3-e/2 < 1) 10000,
    ev_smaller (by linarith : (2/3-e/2)*3 < 2) 2700] with X hx hs hc
  intro H hH
  have hh : 0 < H := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hH.1)
  refine ⟨hx,hh,?_,?_,?_,Nat.mul_div_le _ _,?_⟩
  · rw [rpow_one] at hs
    exact_mod_cast ((mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ) ≤ 10000)).trans hs)
  · have hl : (X:ℝ) ≤ (H:ℝ)*(H:ℝ) := by
      apply le_trans _ (mul_self_le_mul_self (by positivity) hH.1)
      rw [← rpow_add (by positivity)]
      exact (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hx.le (by linarith))
    exact_mod_cast hl
  · have ht : 2700*((H:ℝ)*H*H) ≤ (X:ℝ)*X := by
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_self_le_mul_self (by positivity) hH.2)
          hH.2 (by positivity) (by positivity)) (by norm_num)) ?_
      rw [← rpow_add (by positivity),← rpow_add (by positivity),← sq (X:ℝ)]
      rw [show 2/3-e/2+(2/3-e/2)+(2/3-e/2) = (2/3-e/2)*3 by ring]
      simpa using hc
    exact_mod_cast ht
  · rw [width,mul_add,mul_one,mul_comm (1000*H) (_ / _)]
    exact Nat.lt_div_mul_add (by positivity)

def levels (X : ℕ) (e : ℝ) := range (⌊e*log (X:ℝ)/16⌋₊ + 1)

def span (X : ℕ) (e : ℝ) (j : ℕ) := ⌊(X:ℝ)^(2/3-e/2)/(4:ℝ)^j⌋₊

lemma levels_card (X : ℕ) (e : ℝ) : e*log (X:ℝ) ≤ 16*((levels X e).card:ℝ) := by
  rw [levels,card_range,Nat.cast_add,Nat.cast_one,mul_comm 16,← div_le_iff₀ (by norm_num)]
  exact (Nat.lt_floor_add_one _).le

lemma shrink_bound (hx : 1 < (X:ℝ)) (he : 0 < e) (hj : j ∈ levels X e) :
    (4:ℝ)^j ≤ (X:ℝ)^(e/4) := by
  have hw := log_pos hx
  rw [levels,mem_range,Nat.lt_succ_iff] at hj
  have ht : (j:ℝ) ≤ e*log (X:ℝ)/16 :=
    (Nat.le_floor_iff (by positivity)).mp hj
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow (by positivity)]
  have hf : log 4 ≤ 3 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [ht,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg j),Nat.cast_nonneg (α:=ℝ) j]

lemma ev_levels (he : 0 < e) (he' : e ≤ 0.001) :
    ∀ᶠ X : ℕ in atTop, ∀ j ∈ levels X e, onScale X (span X e j) e := by
  filter_upwards [ev_pow_one,ev_smaller (by linarith : 2/3-e < 2/3-3*e/4) 2]
    with X hx hl
  intro j hj
  have hf := Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^(2/3-e/2)/(4:ℝ)^j)
  refine ⟨?_,hf.trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))⟩
  have hm : 2*(X:ℝ)^(2/3-e) ≤ (X:ℝ)^(2/3-e/2)/(4:ℝ)^j := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans (mul_le_mul hl (shrink_bound hx he hj) (by positivity) (by positivity))
    rw [← rpow_add (by positivity)]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith)
  unfold span
  linarith only [hm,Nat.lt_floor_add_one ((X:ℝ)^(2/3-e/2)/(4:ℝ)^j),
    one_le_rpow hx.le (by linarith : 0 ≤ 2/3-e)]

lemma span_separated (X : ℕ) (e : ℝ) (h : i < j) :
    4 * span X e j ≤ span X e i := by
  have hs : 4*(4:ℝ)^i ≤ (4:ℝ)^j := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) h
  have hk : (span X e j : ℝ) ≤ (X:ℝ)^(2/3-e/2)/(4:ℝ)^j := Nat.floor_le (by positivity)
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ = (span X e j:ℝ) * (4*(4:ℝ)^i) := by ring
    _ ≤ (span X e j:ℝ) * (4:ℝ)^j := by gcongr
    _ ≤ _ := (le_div_iff₀ (by positivity)).mp hk

lemma radius_kernel (X H : ℕ) : Kernel (width X H) (triangle (radius X H)) := by
  unfold radius
  exact triangle_kernel (by omega) (by omega) (by omega)

end Abundance

open Abundance

theorem local_primes (h : LocalVariance) : Erdos470.LocalPrimes := by
  obtain ⟨e,he,he',hv⟩ := h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hv.and ((ev_sizes he he').and (ev_levels he he')))
  refine ⟨M,fun X hX => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hM X hX
  have hh := h₃ 0 (by simp [levels])
  have s := h₂ _ hh
  have hv' := h₁ _ hh
  obtain ⟨B,hB,hp⟩ := bad_bound
    ((mul_le_mul_of_nonneg_right (by norm_num : (5000:ℝ) ≤ 100000)
      (sum_nonneg fun _ _ => sq_nonneg _)).trans hv')
  exact ⟨_,_,B,s.h_pos,s.short,s.long,s.cubic,s.a1,s.a2,hB,hp⟩


end Erdos470.Elementary.Transfer
end
