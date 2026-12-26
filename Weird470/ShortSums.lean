module

public import Weird470.ShortVariation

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


lemma local_sum {V : Type} [AddCommMonoid V] (hu : Ioc u v ⊆ sample X)
    (f : ℕ → V) :
    (∑ n ∈ sample X, if n ∈ Ioc u v then f n else 0) = ∑ n ∈ Ioc u v, f n := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hu]

lemma local_progression {V : Type} [AddCommMonoid V] (hu : Ioc u v ⊆ sample X)
    (f : ℕ → V) (q : ℕ) :
    (∑ n ∈ sample X with q ∣ n, if n ∈ Ioc u v then f n else 0) = ∑ n ∈ progSeg u v q, f n := by
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [mem_filter,progSeg]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu h.1,h.2⟩,h.1⟩⟩

lemma short_total (hu : Ioc u v ⊆ sample X) (c β : ℝ) :
    total X (short X H u v c β) =
      (∑ n ∈ Ioc u v, shortPhase X c β n) / H := by
  unfold total short
  rw [local_sum hu,sum_div]

lemma short_progression (hu : Ioc u v ⊆ sample X) (c β : ℝ) (q : ℕ) :
    progression X (short X H u v c β) q =
      (∑ n ∈ progSeg u v q, shortPhase X c β n) / H := by
  unfold progression short
  rw [local_progression hu,sum_div]

lemma progression_steps (hu : Ioc u v ⊆ sample X) (c β : ℝ) (hq : 1 ≤ q) :
    ‖progression X (short X H u v c β) q‖ =
    ‖∑ i ∈ steps u v q, phase (chirp X q c β i)‖ / H := by
  rw [short_progression hu,map_seg _ hq,norm_div,Complex.norm_natCast]
  simp only [shortPhase,chirp,Nat.cast_mul]

lemma Grid.short_trivial (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (c β : ℝ) (hq : q ∈ Icc 1 (upto X)) :
    ‖progression X (short X H u v c β) q‖ ≤ 9*(q:ℝ)⁻¹ := by
  rw [progression_steps (g.include h he) _ _ (mem_Icc.mp hq).1,div_le_iff₀ (g.width h)]
  apply (norm_sum_le _ _).trans
  simp only [norm_phase,sum_const,nsmul_eq_mul,mul_one]
  exact (g.step_card h hq).trans_eq (by ring)

lemma Grid.short_loss (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (hq : 1 ≤ q) (β : ℝ) :
    loss X (short X H u v 0 β) q ≤ (64*|β| * H+1)/H := by
  have hx := g.include h he
  rw [loss,short_progression hx,short_total hx,div_right_comm _ (H:ℂ) (q:ℂ),← sub_div,norm_div,
    Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [diffSum,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_inv_mul]
    using diff_short h hq β

lemma Grid.linear_mass (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (hβ : β ≠ 0) (ht : |β| ≤ 1/2) :
    ‖total X (short X H u v 0 β)‖ ≤ 4/(|β| * H) := by
  have hp : progression X (short X H u v 0 β) 1 = total X (short X H u v 0 β) := by
    simp [progression,total]
  rw [← hp,progression_steps (g.include h he) _ _ le_rfl,← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hx : ∀ i, inc (chirp X 1 0 β) i = β := by simp [chirp_linear]
  have ha : Arc (steps u v 1) (residue (chirp X 1 0 β) 0) |β| := by
    have he (i) : residue (chirp X 1 0 β) 0 i = β := by simp [residue,hx]
    constructor
    · intro i _
      rw [he]
      exact ⟨le_rfl,ht⟩
    · intro i _ j _
      rw [he,he,← sq]
      exact sq_pos_of_ne_zero hβ
    · intro i _ j _ _
      rw [he,he]
  unfold steps at ha ⊢
  simpa using arc_bound (abs_pos.mpr hβ) (by norm_num) le_rfl (unit_amp _) ha

lemma Grid.even_spread (g : Grid X s) (h : LocalRange X H u v e)
    (hf : ∀ q ∈ Icc 1 (upto X), loss X F q ≤ s^11/H) :
    spread X (upto X) F ≤ 1/s^2 := by
  have hs := g.pos
  have hH := g.width h
  unfold spread
  apply (sum_le_sum (s:=Icc 1 (upto X)) (fun q hq =>
    mul_le_mul (g.tau q hq) (hf q hq) (norm_nonneg _) hs.le)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  apply (mul_le_mul_of_nonneg_right g.level (by positivity : 0 ≤ s*(s^11/H))).trans
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hH (by positivity),one_mul]
  apply le_trans _ (g.low h)
  simp only [← pow_succ',← pow_add]
  exact pow_le_pow_right₀ g.one (by decide)

lemma Grid.slow_spread (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (hβ : |β| * H ≤ s^10) :
    spread X (upto X) (short X H u v 0 β) ≤ 1/s^2 := by
  apply g.even_spread h
  intro q hq
  apply (g.short_loss h he (mem_Icc.mp hq).1 β).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_succ s 10]
  nlinarith only [hβ,g.large,g.step (by decide : 1 ≤ 10)]

lemma Grid.fast_spread (g : Grid X s) {S : Finset ℕ}
    (hS : (∑ q ∈ S, (q:ℝ)⁻¹) ≤ 1/s^18)
    (ht : ∀ q ∈ Icc 1 (upto X), ‖progression X F q‖ ≤ 9*(q:ℝ)⁻¹)
    (hg : ∀ q ∈ Icc 1 (upto X), q ∉ S →
      ‖progression X F q‖ ≤ (q:ℝ)⁻¹/s^5) :
    ‖total X F‖ ≤ 1/s^5 ∧ spread X (upto X) F ≤ 1/s^2 := by
  have hs := g.pos
  have ha : 1 ∉ S := by
    intro h
    have hh := (single_le_sum (f:=fun i : ℕ => (i:ℝ)⁻¹)
      (fun i _ => by positivity) h).trans hS
    simp only [Nat.cast_one,inv_one,le_div_iff₀ (by positivity : 0 < s^18),one_mul] at hh
    linarith [g.step (by decide : 1 ≤ 18)]
  have hm : ‖total X F‖ ≤ 1/s^5 := by
    simpa [progression,total] using hg 1 (mem_Icc.mpr ⟨le_refl _,g.upto_pos⟩) ha
  refine ⟨hm,?_⟩
  have hp (q : ℕ) (hq : q ∈ Icc 1 (upto X)) :
      loss X F q ≤ (if q ∈ S then 9*(q:ℝ)⁻¹ else 0) + 2*((q:ℝ)⁻¹/s^5) := by
    apply (norm_sub_le _ _).trans
    rw [norm_div,Complex.norm_natCast]
    have h₁ : ‖total X F‖/(q:ℝ) ≤ (q:ℝ)⁻¹/s^5 :=
      (div_le_div_of_nonneg_right hm (by positivity)).trans_eq (by ring)
    split
    · exact (add_le_add (ht _ hq) h₁).trans
        (by nlinarith only [show 0 ≤ (q:ℝ)⁻¹/s^5 by positivity])
    · rename_i he
      exact (add_le_add (hg _ hq he) h₁).trans_eq (by ring)
  have h₁ : (∑ q ∈ Icc 1 (upto X) with q ∈ S, (q:ℝ)⁻¹) ≤ 1/s^18 :=
    (sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun i _ _ => by positivity)).trans hS
  have h₂ := g.harmonic (upto X)
    (by rw [← g.full]; exact g.level.trans (pow_le_pow_right₀ g.one (by decide)))
  unfold spread
  apply (sum_le_sum (s:=Icc 1 (upto X)) (fun q hq =>
    mul_le_mul (g.tau q hq) (hp q hq) (norm_nonneg _) hs.le)).trans
  rw [← mul_sum,sum_add_distrib,← sum_filter,← mul_sum,← mul_sum,← sum_div]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 9))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ s^5))
      (by norm_num : (0:ℝ) ≤ 2))) hs.le).trans
  have h₃ := one_div_le_one_div_of_le (show 0 < s^4 by positivity)
    (pow_le_pow_right₀ g.one (by decide : 4 ≤ 18))
  apply (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ)≤9))
      (2*(s/s^5))) hs.le).trans
  rw [show s * (9 * (1/s^4)+2*(s/s^5)) = 11/s^3 by field_simp; ring]
  field_simp
  linarith only [g.large]

lemma Grid.fast_short (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (ht : T ≤ s) (hb : |β| ≤ T*H/X) (hc : |c| ≤ s)
    (hc' : c ≠ 0 → 1 ≤ |c| * s) (hh : c ≠ 0 ∨ s^10 ≤ |β| * H) :
    ‖total X (short X H u v c β)‖ ≤ 1/s^5 ∧
      spread X (upto X) (short X H u v c β) ≤ 1/s^2 := by
  have hs := g.pos
  have hw := g.width h
  have hs' := g.low h
  by_cases h₀ : c = 0
  · subst c
    have hh' := hh.resolve_left (not_not.mpr rfl)
    have hx := (g.spaced_line (g.high h he) ht hb).near_sum g
    have hu := hx.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ g.one (by decide : 18 ≤ 32)))
    apply g.fast_spread hu (fun _ => g.short_trivial h he 0 β)
    intro q hq ha
    rw [progression_steps (g.include h he) _ _ (mem_Icc.mp hq).1]
    unfold steps
    apply (div_le_div_of_nonneg_right (g.linear_sum hs' (g.high h he) ht hb hh' hq ha
      _ _ _ (chirp_linear X q β)) hw.le).trans_eq
    field_simp
  · apply g.fast_spread (g.close_sum hc) (fun _ => g.short_trivial h he c β)
    intro q hq ha
    rw [progression_steps (g.include h he) _ _ (mem_Icc.mp hq).1]
    apply (div_le_div_of_nonneg_right (g.chirp_sum hs' (hc' h₀) hc hq (g.step_card h hq) ha β)
      hw.le).trans_eq
    field_simp

lemma Grid.small_frequency (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    (ht : T ≤ s) (hb : |β| ≤ T*H/X) : |β| ≤ 1/2 := by
  have hs := g.pos
  have hx := g.base
  have h₁ := ((le_div_iff₀ (by positivity)).mp hb).trans
    ((mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) H)).trans
      (mul_le_mul_of_nonneg_left (g.high h he) hs.le))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<X)
  apply h₁.trans
  rw [← g.full,← pow_succ',show 1000 = 332+668 by decide,pow_add s 332,← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by linarith only [g.step (by decide : 1 ≤ 332)])

lemma oscillatory (c T : ℝ) (he : 0 < e) (hη : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ᶠ X : ℕ in atTop, ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v e →
      |β| ≤ T * H / X → (c ≠ 0 ∨ A ≤ |β| * H) →
      ‖total X (short X H u v c β)‖ ≤ η ∧
      spread X (upto X) (short X H u v c β) ≤ η/log (X:ℝ) := by
  let A := max 1 (4/η)
  refine ⟨A,le_max_left _ _,?_⟩
  have ev (B : ℝ) : ∀ᶠ X : ℕ in atTop, B ≤ ruler X :=
    ev_pow (by norm_num) B
  filter_upwards [ev_grid,ev T,ev |c|,ev (1/|c|),ev (1/η)] with X g ht hc hc' hs
  intro H u v β h hb hh
  have h₁ := g.pos
  have h₂ := g.one
  have hw := log_pos g.base
  have h₃ : 1/ruler X ≤ η := (div_le_iff₀ h₁).mpr (by rw [mul_comm]; exact (div_le_iff₀ hη).mp hs)
  have hr : 1/ruler X^2 ≤ η/log (X:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hw,one_mul,sq,← mul_assoc]
    exact g.logs.trans (le_mul_of_one_le_left h₁.le ((div_le_iff₀ h₁).mp h₃))
  by_cases hf : c ≠ 0 ∨ ruler X^10 ≤ |β| * H
  · have h₄ : c ≠ 0 → 1 ≤ |c| * ruler X :=
      fun hn => by rw [mul_comm]; exact (div_le_iff₀ (abs_pos.mpr hn)).mp hc'
    obtain ⟨ha,hb'⟩ := g.fast_short h he.le ht hb hc h₄ hf
    exact ⟨ha.trans ((one_div_le_one_div_of_le h₁ (le_self_pow₀ h₂ (by decide : 5 ≠ 0))).trans h₃),
      hb'.trans hr⟩
  push Not at hf
  obtain ⟨rfl,hf⟩ := hf
  have hh' := hh.resolve_left (not_not.mpr rfl)
  have hm : 4/η ≤ |β| * H := (le_max_right _ _).trans hh'
  have hp : 0 < |β| * H := lt_of_lt_of_le (by positivity) hm
  have hβ : β ≠ 0 := abs_pos.mp (pos_of_mul_pos_left hp (by positivity))
  refine ⟨(g.linear_mass h he.le hβ (g.small_frequency h he.le ht hb)).trans ?_,
    (g.slow_spread h he.le hf.le).trans hr⟩
  rw [div_le_iff₀ hp,mul_comm]
  exact (div_le_iff₀ hη).mp hm


end Transfer
end Erdos470.Elementary
end
