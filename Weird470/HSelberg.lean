module

public import Weird470.HRemainder

/-!
# Choosing the roughness and sieve scales

Put r = 1/L, h = r³ and δ = r⁴/60. Then 20Lδ = h/3.
The low range contributes O(r) and the high range O(r²), even after
the cost of outer harmonic summation. All choices precede the X limit.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {q : ℕ} {b K t ε r F E : ℝ}

private theorem exp_cost {x : ℝ} (hx : 0 < x) :
    exp (-x) ≤ (Nat.factorial 10 : ℝ) * (x⁻¹)^10 := by
  rw [exp_neg]
  have hf : 0 < (Nat.factorial 10:ℝ) := by positivity
  have h := pow_div_factorial_le_exp x hx.le 10
  refine ((inv_le_inv₀ (exp_pos x) (by positivity)).mpr h).trans_eq ?_
  rw [inv_div,inv_pow,div_eq_mul_inv]

private theorem sieve_cost (hr : 0 < r) (h : E ≤ F*r^10) :
    4*E/(r^4/60) ≤ 240*F*r^6 := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

private theorem low_cost (K : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    (r^3)^2*roughCost K (r^3) (r^4/60) ≤ (2+60*K)*r^5 := by
  unfold roughCost
  have h : r^6 ≤ r^5 := by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hr'
      (by positivity : 0 ≤ r^5)
  have h' : (r^3)^2 * (2+K*r^3/(r^4/60)) = 2*r^6 + 60*K*r^5 := by
    field_simp
  rw [h']
  linarith only [h]

private theorem outer_cost (K b : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    roughCost K b (r^4/60) ≤ (2+60*K*b)/r^4 := by
  unfold roughCost
  rw [le_div_iff₀ (by positivity),add_mul]
  have h : K*b/(r^4/60)*r^4 = 60*K*b := by field_simp
  rw [h]
  linarith only [pow_le_one₀ hr.le hr' (n := 4)]

private def costConst (K b F : ℝ) :=
  9*b+6 + (2+60*K*b) * ((2+60*K)+2*b^2*(240*F*b+2))

private theorem selberg_decay (hK : 0 ≤ K) (hb : 0 < b) (hF : 0 ≤ F)
    (hr : 0 < r) (hr' : r ≤ 1) (hE : 0 ≤ E) (h : E ≤ F*r^10) :
    selbergCost K b (r^3) (r^4/60) (4*E/(r^4/60)) (r^6) ≤ costConst K b F * r := by
  have hd : r^4/60 ≤ r := by
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hr' (n := 3)) hr.le
    linarith only [h₁,hr]
  have h₁ := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 9*b+6)
  have h₂ : 4*E/(r^4/60)*b+2*r^6 ≤ (240*F*b+2)*r^5 := by
    refine (add_le_add (mul_le_mul_of_nonneg_right (sieve_cost hr h) hb.le) le_rfl).trans ?_
    have h₃ : r^6 ≤ r^5 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hr'
    exact le_trans (le_of_eq (by ring : 240*F*r^6*b+2*r^6 = (240*F*b+2)*r^6))
      (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have h₃ := add_le_add (low_cost K hr hr') (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*b^2))
  have h₄ := rough_cost_pos hK (by positivity : 0 ≤ r^3) (by positivity : 0 < r^4/60)
  refine (add_le_add h₁ (mul_le_mul (outer_cost K b hr hr') h₃ (by positivity)
    (by positivity))).trans_eq ?_
  unfold costConst
  field_simp


/-- Uniform cancellation in Selberg's identity, for an arbitrary fixed period. -/
theorem hasSelberg (hq : 0 < q) (C : ℝ) (ht : 0 < t) : HasSelberg q C t := by
  intro a b ε ha hab he
  obtain ⟨K,hK,hm⟩ := rough_prefix_bound
  obtain ⟨L₀,h₀,hw⟩ := harmonic_weights
  have hK' : 0 ≤ K := by linarith
  have hb := ha.trans hab
  let F := (Nat.factorial 10:ℝ)
  have hF : 0 ≤ F := by unfold F; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (max (L₀:ℝ) (max b⁻¹ (costConst K b F/ε)))
  obtain ⟨hL₀,hL⟩ := max_lt_iff.mp hL
  have h₀' : (1:ℝ) ≤ L₀ := by exact_mod_cast h₀
  have hL' := h₀'.trans_lt hL₀
  have hL'' : (0:ℝ) < L := by linarith
  obtain ⟨hbL,hεL⟩ := max_lt_iff.mp hL
  let r := (L:ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ hL'.le
  have hrb : r ≤ b := (inv_le_comm₀ hL'' hb).mpr hbL.le
  have hh : r^3 ≤ b := le_trans (by
    rw [pow_succ]
    exact mul_le_of_le_one_left hr.le (pow_le_one₀ hr.le hr')) hrb
  have hd : 0 < r^4/60 := by positivity
  have hdh : r^4/60 ≤ r^3 := by
    rw [pow_succ]
    have h := mul_le_of_le_one_right (by positivity : 0 ≤ r^3) hr'
    linarith only [h,hr,show 0 ≤ r^3 by positivity]
  have hd' := hdh.trans (pow_le_one₀ hr.le hr')
  have hs : (r^4/60) * (20*L : ℕ) ≤ r^3/3 := by
    push_cast
    unfold r
    field_simp
    norm_num
  have hw' := hw L (Nat.cast_le.mp hL₀.le) _ _ hd hs
  have hdec := selberg_decay hK' hb hF hr hr' (exp_pos (-(L:ℝ))).le (exp_cost hL'')
  have hdec' : costConst K b F * r ≤ ε := by
    rw [show r = (L:ℝ)⁻¹ by rfl,← div_eq_mul_inv,div_le_iff₀ hL'']
    exact ((div_lt_iff₀ he).mp hεL).le.trans_eq (mul_comm _ _)
  filter_upwards [selberg_cost_bound hq C ht (by positivity : 0 < r^6) hd hd' hdh hh
    hab.le hK' (by positivity) (by positivity) (fun y hy => hm _ y hd hy) hw'] with X h
  intro ξ hξ u hut hu
  exact (h ξ hξ u hut hu).trans (hdec.trans hdec')

end Erdos470.Elementary
end
