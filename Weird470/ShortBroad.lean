module

public import Weird470.ShortEnvelope

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}


lemma log_gap_upper {x : ℝ} (hx : 0 < x) : log (x+1) - log x ≤ 1/x := by
  rw [← log_div (by positivity) hx.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans_eq
  rw [add_div,div_self hx.ne']
  ring

lemma log_gap_lower {x : ℝ} (hx : 0 < x) : 1/(x+1) ≤ log (x+1) - log x := by
  have hh := log_le_sub_one_of_pos (by positivity : 0 < x/(x+1))
  rw [log_div hx.ne' (by positivity)] at hh
  have he : x/(x+1)+1/(x+1) = 1 := by rw [← add_div,div_self (by positivity)]
  linarith only [hh,he]

lemma local_harmonic {u v : ℕ} (hl : 1 ≤ u) (h : u ≤ v) :
    log ((v:ℝ)+1)-log ((u:ℝ)+1) ≤ (∑ n ∈ Ioc u v, 1/(n:ℝ)) ∧
    (∑ n ∈ Ioc u v, 1/(n:ℝ)) ≤ log (v:ℝ)-log (u:ℝ) := by
  induction v,h using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    have hp : 0 < (v:ℝ) := by exact_mod_cast hl.trans h
    rw [sum_Ioc_succ_top h,Nat.cast_succ]
    exact ⟨by linarith only [ih.1,log_gap_upper (by positivity : 0 < (v:ℝ)+1)],
      by linarith only [ih.2,log_gap_lower hp]⟩

lemma broad_amount (hx : 1 < (X:ℝ)) (hb : 1 ≤ b) :
    |(∑ n ∈ Ioc X (farEnd X b), 1/(n:ℝ)) - b| ≤ 1/(X:ℝ) := by
  have hX : 1 ≤ X := by exact_mod_cast hx.le
  have hh := local_harmonic hX (far_lower X hb)
  have hn := hX.trans (far_lower X hb)
  have h₁ : log (farEnd X b:ℝ) ≤ b+log (X:ℝ) := by
    have he := log_le_log (by positivity : (0:ℝ)<farEnd X b)
      (Nat.floor_le (by positivity : 0 ≤ exp b * X))
    rwa [log_mul (by positivity) (by positivity),log_exp] at he
  have h₂ : b+log (X:ℝ) ≤ log ((farEnd X b:ℝ)+1) := by
    have he := log_le_log (by positivity : 0 < exp b * (X:ℝ))
      (Nat.lt_floor_add_one _).le
    rwa [log_mul (by positivity) (by positivity),log_exp] at he
  have hh' := log_gap_upper (by positivity : (0:ℝ)<X)
  exact abs_le.mpr ⟨by linarith only [h₂,hh.1,hh'],by linarith only [h₁,hh.2,(by positivity : 0 ≤ 1/(X:ℝ))]⟩

lemma broad_sum (hh : exp b ≤ X) :
    total X (broad X b) = Complex.ofReal (∑ n ∈ Ioc X (farEnd X b), 1/(n:ℝ)) := by
  unfold total broad
  rw [← show farEnd X b = ⌊exp b * (X:ℝ)⌋₊ from rfl,local_sum (far_include hh) (fun n => 1/(n:ℂ))]
  simp

lemma broad_loss (hb : 1 ≤ b) (hh : exp b ≤ X) (hq : 1 ≤ q) :
    loss X (broad X b) q ≤ 1/(X:ℝ) := by
  have hx : 0 < (X:ℝ) := (exp_pos _).trans_le hh
  have he : progression X (broad X b) q - total X (broad X b)/q =
      Complex.ofReal (diffSum q X (farEnd X b) (fun n => 1/(n:ℝ))) := by
    rw [broad_sum hh]
    unfold progression broad diffSum
    rw [← show farEnd X b = ⌊exp b * (X:ℝ)⌋₊ from rfl,local_progression (far_include hh) (fun n => 1/(n:ℂ))]
    simp only [smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_sum,
      Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_inv_mul]
  rw [loss,he,Complex.norm_real,Real.norm_eq_abs]
  exact (diff_harmonic hq (far_lower X hb)).trans
    (one_div_le_one_div_of_le hx (by simp))

lemma total_sub (F F' : ℕ → ℂ) (c : ℂ) :
    total X (fun n => F n - c*F' n) = total X F - c*total X F' := by
  simp only [total,sum_sub_distrib,mul_sum]

lemma loss_sub (F F' : ℕ → ℂ) (c : ℂ) (q : ℕ) :
    loss X (fun n => F n - c*F' n) q ≤ loss X F q + ‖c‖*loss X F' q := by
  unfold loss
  rw [total_sub,← norm_mul]
  have he : progression X (fun n => F n - c*F' n) q =
      progression X F q - c*progression X F' q := by
    simp only [progression,sum_sub_distrib,mul_sum]
  rw [he,sub_div,sub_sub_sub_comm,mul_div_assoc,← mul_sub]
  exact norm_sub_le _ _

lemma Grid.compare_total (g : Grid X s) (h : LocalRange X H u v e)
    (he : 0 ≤ e) (hb : 1 ≤ b) (hh : exp b ≤ X) :
    ‖total X (compareTest X H u v b)‖ ≤ 8/X := by
  let t := ((v:ℝ)-u)/((H:ℝ)*b)
  have hb' : 0 < b := by linarith
  have ht := g.ratio h hb
  have hf : total X (short X H u v 0 0) = Complex.ofReal (t*b) := by
    rw [short_total (g.include h he)]
    have hp : t*b = ((v:ℝ)-u)/H := by unfold t; field_simp
    rw [hp,← h.card]
    simp [shortPhase]
  unfold compareTest
  rw [total_sub,hf,broad_sum hh,Complex.ofReal_mul,← mul_sub,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm]
  exact (mul_le_mul ht (broad_amount g.base hb) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

lemma Grid.compare_spread (g : Grid X s) (h : LocalRange X H u v e)
    (he : 0 ≤ e) (hb : 1 ≤ b) (hh : exp b ≤ X) :
    spread X (upto X) (compareTest X H u v b) ≤ 1/s^2 := by
  have hw := g.width h
  have hx := g.base
  have hH : H ≤ X := by have := g.fits h he; omega
  apply g.even_spread h
  intro q hq
  have hp := (mem_Icc.mp hq).1
  unfold compareTest
  apply (loss_sub (X:=X) _ _ _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  have h' := g.short_loss h he hp 0
  simp only [abs_zero,mul_zero,zero_mul,zero_add] at h'
  apply (add_le_add h' (mul_le_mul (g.ratio h hb) (broad_loss hb hh hp)
    (norm_nonneg _) (by norm_num))).trans
  have h₁ := one_div_le_one_div_of_le hw (Nat.cast_le.mpr hH)
  apply (add_le_add_right (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤8)) _).trans
  rw [← mul_div_assoc,mul_one,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [g.step (by decide : 1 ≤ 11)]) hw.le

theorem comparison_inputs (he : 0 < e) (hb : 1 ≤ b) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, LocalRange X H u v e →
      ∃ G, Envelope X (8+8*exp b) (compareTest X H u v b) G ∧
      ‖total X (compareTest X H u v b)‖ ≤ η ∧
      spread X (upto X) (compareTest X H u v b) ≤ η/log (X:ℝ) := by
  filter_upwards [ev_grid,ev_real (exp b),ev_real (8/η),
    ev_pow (by norm_num : (0:ℝ)<0.001) (1/η)] with X g hh hx hs
  intro H u v h
  have hX := g.base
  refine ⟨_,g.compare_envelope h he.le hb hh,(g.compare_total h he.le hb hh).trans ?_,
    (g.compare_spread h he.le hb hh).trans ?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hη).mp hx
  · have hs' := g.pos
    have hW := log_pos hX
    have hh' : 1 ≤ η * ruler X := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hs
    rw [div_le_div_iff₀ (by positivity) hW,one_mul,sq,← mul_assoc]
    exact g.logs.trans (le_mul_of_one_le_left hs'.le hh')


end Transfer
end Erdos470.Elementary
end
