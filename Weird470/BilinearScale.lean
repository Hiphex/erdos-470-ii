module

public import Weird470.BlockCutoffs

/-!
# Type II cancellation from local quadratic sums

The choices of all Fourier, shift, and cell cutoffs have been made.
Only the displayed scale and central quadratic-sum hypotheses remain.
-/

@[expose] public section

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

variable {N X H M U : ℕ} {W L : ℝ}

private lemma log_budget (hX : 1 ≤ (X:ℝ)) (hW : (10:ℝ)^6 ≤ W)
    (hlog : Real.log (X:ℝ) ≤ W) : logScale X ≤ W^100 := by
  have hx := zero_lt_one.trans_le hX
  have hw : 1 ≤ W := by linarith only [hW]
  have he := Real.log_le_log (by positivity : 0 < 2*(X:ℝ)+2)
    (show 2*(X:ℝ)+2 ≤ 4*X by linarith only [hX])
  rw [Real.log_mul (by norm_num) hx.ne'] at he
  apply le_trans _ (pow_le_pow_right₀ hw (by norm_num : 2 ≤ 100))
  unfold logScale
  nlinarith only [he, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4), hlog, hW]

private lemma vertical_width (hx : 0 < (X:ℝ)) (hm : 0 < (M:ℝ))
    (hW : (10:ℝ)^6 ≤ W) (hs : M^2 ≤ 2*X) (hlo : W^2200 ≤ (H:ℝ)^2/X) :
    W^1000 ≤ H/(M:ℝ) := by
  have hw : 1 ≤ W := by linarith only [hW]
  have hp := zero_lt_one.trans_le hw
  have he : 2*W^2000 ≤ W^2200 := by
    apply le_trans _ (pow_le_pow_right₀ hw (by norm_num : 2001 ≤ 2200))
    rw [show W^2001 = W * W^2000 by rw [← pow_succ']]
    exact mul_le_mul_of_nonneg_right (by linarith only [hW]) (by positivity)
  have hs' : (M:ℝ)^2 ≤ 2*X := by exact_mod_cast hs
  have ht : (W^1000)^2 ≤ (H/(M:ℝ))^2 := by
    rw [← pow_mul, div_pow, le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ W^(1000*2))).trans
    rw [show 1000*2=2000 by norm_num]
    linarith only [(le_div_iff₀ hx).mp (he.trans hlo)]
  exact le_of_sq_le_sq ht (by positivity)

private lemma small_scale (hx : 0 < (X:ℝ)) (hy : 0 < (H:ℝ)) (hW : (10:ℝ)^6 ≤ W)
    (hup : W^30000 ≤ 27*(X:ℝ)^2/H^3) :
    (H/(X:ℝ))*((H:ℝ)^2/X)*(W^10000)^2*(W^100)^6 ≤ 1 := by
  have hw : 1 ≤ W := by linarith only [hW]
  have hp := zero_lt_one.trans_le hw
  have he : 27*W^20600 ≤ W^30000 := by
    apply le_trans _ (pow_le_pow_right₀ hw (by norm_num : 20601 ≤ 30000))
    rw [show W^20601 = W * W^20600 by rw [← pow_succ']]
    exact mul_le_mul_of_nonneg_right (by linarith only [hW]) (by positivity)
  have ht := (le_div_iff₀ (by positivity : 0 < (H:ℝ)^3)).mp (he.trans hup)
  rw [show H/(X:ℝ)*((H:ℝ)^2/X)*(W^10000)^2*(W^100)^6 =
    W^20600*(H:ℝ)^3/(X:ℝ)^2 by ring, div_le_iff₀ (by positivity)]
  linarith only [ht]

private lemma large_floor {a d R : ℝ} (ha : 1 ≤ a) (hd : 2 ≤ d) (hr : d^5 ≤ R) :
    a*d^4 ≤ (⌊a*R⌋₊:ℝ) := by
  have ht : 1 ≤ a*d^4 := one_le_mul_of_one_le_of_one_le ha
    (one_le_pow₀ (by linarith only [hd] : 1 ≤ d))
  have he : a*d^5 = a*d^4*d := by ring
  linarith only [Nat.lt_floor_add_one (a*R), ht, he,
    mul_le_mul_of_nonneg_left hr (zero_le_one.trans ha),
    mul_le_mul_of_nonneg_left hd (zero_le_one.trans ht)]

private lemma make_scale (hX : 2*H ≤ X) (hH : 1 ≤ H)
    (hW : (10:ℝ)^6 ≤ W) (hlog : Real.log (X:ℝ) ≤ W)
    (hU : ((X:ℝ)/H)*W^1000 ≤ U) (hup : W^30000 ≤ 27*(X:ℝ)^2/H^3)
    (hlo : W^2200 ≤ (H:ℝ)^2/X) (hL0 : 0 ≤ L) (hL : L ≤ 10^6 * (H:ℝ)/X)
    (hM : U < M) (hm : M ≤ H) (hs : M^2 ≤ 2*X) :
    ∃ A B ℓ K : ℕ, CutScale X H M A B ℓ K (H/(X:ℝ)) ((H:ℝ)^2/X)
      (M*(H/(X:ℝ))) (H/(M:ℝ)) (W^100) (W^10000) L W := by
  let q := H/(X:ℝ)
  let a := M*q
  let b := H/(M:ℝ)
  let d := W^100
  let R := W^10000
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hx := zero_lt_one.trans_le hx1
  have hy1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hy := zero_lt_one.trans_le hy1
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hm' := zero_lt_one.trans_le hm1
  have hw : 1 ≤ W := by linarith only [hW]
  have hp := zero_lt_one.trans_le hw
  have hd : 2 ≤ d := (show 2 ≤ W by linarith only [hW]).trans
    (le_self_pow₀ hw (by norm_num : 100 ≠ 0))
  have dq : d^2 ≤ W^1000 := by
    unfold d
    rw [← pow_mul]
    exact pow_le_pow_right₀ hw (by norm_num)
  have hR : d^5 ≤ R := by
    unfold R d
    rw [← pow_mul]
    exact pow_le_pow_right₀ hw (by norm_num)
  have ha : W^1000 ≤ a := by
    have ht := hU.trans (Nat.cast_le.mpr hM.le)
    unfold a q
    field_simp at ht ⊢
    linarith only [ht]
  have hb : W^1000 ≤ b := vertical_width hx hm' hW hs hlo
  have ha1 : 1 ≤ a := (one_le_pow₀ hw).trans ha
  have ha' := zero_lt_one.trans_le ha1
  have hb' := zero_lt_one.trans_le ((one_le_pow₀ hw).trans hb)
  have hd' := zero_lt_one.trans_le (show 1 ≤ d by linarith only [hd])
  have hR' : 0 < R := by unfold R; positivity
  have hdM : d^2 ≤ (M:ℝ) := by
    apply (dq.trans ha).trans
    exact mul_le_of_le_one_right hm'.le
      ((div_le_one hx).mpr (Nat.cast_le.mpr (by omega : H ≤ X)))
  refine ⟨⌊8*a⌋₊,⌊8*b⌋₊,⌊a*R⌋₊,⌊a*d^5⌋₊,?_,hW,rfl,ha,hb,rfl,rfl,
    Nat.floor_le (by positivity),hX,hm⟩
  refine ⟨hx1,hy1,hm1,hdM,by positivity,by field_simp,by ring,rfl,by field_simp,
    by field_simp,one_le_pow₀ hw,one_le_pow₀ hw,dq.trans ha,dq.trans hb,
    small_scale hx hy hW hup,log_budget hx1 hW hlog,
    Nat.floor_le (by positivity),Nat.floor_le (by positivity),Nat.floor_le (by positivity),
    large_floor ha1 hd hR,large_floor ha1 hd (le_refl _),hL0,?_⟩
  rwa [← mul_div_assoc]



/-- Finite Type II estimate at the logarithmic scales used by the prime
reduction. N is the padding period, H the full support radius, U the
small-factor cutoff, and D an upper bound for the dyadic depth. -/
theorem Window.bilinear_scale {D : ℕ} {g : ℕ → ℝ}
    (h : Window X H g 192 L) (hX : 2*H ≤ X) (hH : 1 ≤ H) (hN : N = 64*H+1)
    (hW : (10:ℝ)^6 ≤ W) (hlog : Real.log (X:ℝ) ≤ W)
    (hU : ((X:ℝ)/H)*W^1000 ≤ U) (hup : W^30000 ≤ 27*(X:ℝ)^2/H^3)
    (hlo : W^2200 ≤ (H:ℝ)^2/X) (hL : L ≤ 10^6 * (H:ℝ)/X)
    (hD : X+H < 2^D*(U+1)) (hsmall : (X+H).sqrt ≤ H)
    (hw : ∀ α β : ℝ, |α| ≤ (⌊W^401⌋₊:ℝ)/(2*(X:ℝ)) → |β| ≤ ((H:ℝ)^2/X * W^2000)/N →
      ‖quadWave X H g α β‖ ≤ N * (1/W^1000)) :
    BilinearBound X H U g (2 * D * ((H:ℝ)/W^15)) := by
  have : NeZero N := ⟨by omega⟩
  have hp : 0 < W := by linarith only [hW]
  apply h.bilinear hX hD (by positivity : 0 ≤ (H:ℝ)/W^15) hsmall
    (bandParams W (W^100) ((H:ℝ)^2/X)) (wideRows N H (W^100)) hw
  intro M hM hm
  have hs : M^2 ≤ 2*X := by
    rw [sq]
    exact (Nat.le_sqrt.mp hm).trans (by omega)
  obtain ⟨A,B,ℓ,K,r⟩ := make_scale hX hH hW hlog hU hup hlo h.diff_nonneg hL
    hM (hm.trans hsmall) hs
  exact ⟨A,B,ℓ,K,r.ready hN,r.cost hN⟩


end PrimeReduction.Lattice
end
