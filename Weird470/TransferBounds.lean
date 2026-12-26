module

public import Weird470.TransferMark

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}


variable {D B P : ℕ} {u v : ℕ → ℝ}

lemma selected_zero (h : Envelope X C F G) (hh : C*X < ((D:ℝ)+1)*(M+1:ℝ))
    (hd : D < d) (z : ℕ) :
    atFactor X d F (select z M) = 0 := by
  apply sum_eq_zero
  intro r _
  unfold select
  split
  · rename_i hr
    have he : F (d*r) = 0 := by
      by_contra he
      have hu := (h.where he).2
      rw [Nat.cast_mul] at hu
      have h₁ : (D:ℝ)+1 ≤ d := by exact_mod_cast hd
      have h₂ : (M:ℝ)+1 ≤ r := by exact_mod_cast hr
      exact hh.not_ge ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans hu)
    rw [he,smul_zero]
  · rw [zero_smul]

lemma selected_eq (h : Envelope X C F G) (hc : 1 ≤ C) (hl : C*d*M < (X:ℝ)) (z : ℕ) :
    atFactor X d F (select z M) = atFactor X d F (rho z) := by
  refine sum_congr rfl ?_
  intro r _
  unfold select
  split
  · rfl
  · rename_i hr
    have he : F (d*r) = 0 := by
      by_contra he
      have hu := (h.where he).1
      rw [Nat.cast_mul,← mul_assoc] at hu
      exact hl.not_ge (hu.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (not_lt.mp hr)) (by positivity)))
    simp [he]

lemma select_abs (z M r : ℕ) : |select z M r| ≤ rho z r := by
  unfold select
  split
  · exact (abs_of_nonneg (rho_nonneg _ _)).le
  · simpa using rho_nonneg z r

def remainder (X R D : ℕ) (μ C : ℝ) :=
  R*(C/(X:ℝ)^(0.65:ℝ)) + μ*C^3/D

lemma Rule.selected (r : Rule z R μ ν u v) (h : Envelope X C F G)
    (hX : 1 < (X:ℝ)) (hC : 1 ≤ C) (hc : C ≤ X)
    (hd : 1 ≤ d) (hD : 1 ≤ D) (hM : 1 ≤ M) (hh : (D:ℝ)*M ≤ C*X) :
    ‖atFactor X d F (select z M)‖ ≤
      (∑ e ∈ Icc 1 R, loss X F (d*e)) + (μ*‖total X F‖+ν*C)/d +
        remainder X R D μ C := by
  have hp := r.pos
  have hν := r.err_pos
  have h₁ : 0 ≤ ∑ e ∈ Icc 1 R, loss X F (d*e) := sum_nonneg fun _ _ => norm_nonneg _
  unfold remainder
  by_cases hl : C*d*M < (X:ℝ)
  · rw [selected_eq h hC hl]
    exact (r.full h hX hc hd).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  have h' : (D:ℝ) ≤ C^2*d := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<M)
    exact hh.trans ((mul_le_mul_of_nonneg_left (not_lt.mp hl)
      (by positivity : 0 ≤ C)).trans_eq (by ring))
  have he : μ*C/d ≤ μ*C^3/D := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ μ*C)).trans_eq (by ring)
  have hx : 0 ≤ (μ*‖total X F‖+ν*C)/d := by positivity
  exact (atFactor_compare h d (select_abs z M)).trans
    ((r.upper_R h hX hc hd).trans (by linarith only [h₁,he,hx]))

lemma spread_sum (hP : D*R ≤ P) (X : ℕ) (F : ℕ → ℂ) :
    (∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 R, loss X F (d*e)) ≤ spread X P F := by
  let S := (Icc 1 D) ×ˢ (Icc 1 R)
  let f : ℕ × ℕ → ℕ := fun x => x.1*x.2
  have hu : ∀ x ∈ S, f x ∈ Icc 1 P := by
    intro x hx
    obtain ⟨hd,he⟩ := mem_product.mp hx
    obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
    obtain ⟨he,he'⟩ := mem_Icc.mp he
    exact mem_Icc.mpr ⟨Nat.mul_pos hd he,(Nat.mul_le_mul hd' he').trans hP⟩
  rw [← sum_product',← sum_fiberwise_of_maps_to hu]
  refine sum_le_sum ?_
  intro q hq
  have hq' := (mem_Icc.mp hq).1
  let T := S.filter (fun x => f x = q)
  have hc : T.card ≤ q.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      have he : x.1*x.2 = q := (mem_filter.mp hx).2
      exact Nat.mem_divisors.mpr ⟨⟨_,he.symm⟩,by omega⟩
    · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
      change a = c at he
      subst c
      have hab : a*b = q := (mem_filter.mp hp).2
      have had : a*d = q := (mem_filter.mp hq).2
      have ha : 0 < a := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).1
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha (hab.trans had.symm))
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (by exact norm_nonneg _ : 0 ≤ loss X F q))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun x hx => le_of_eq (congrArg (loss X F) (mem_filter.mp hx).2))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset (ι → ℕ)}

def multiplicity (K : ℕ) := (2^K:ℕ)^K
def volume (K : ℕ) := exp K * (2*exp 1)^K

lemma tape_fiber_bound (hs : S ⊆ tapes z N ι) (hk : Fintype.card ι ≤ K)
    (hn : d < (z+1)^K) :
    (fiber S d).card ≤ multiplicity K := by
  by_cases h : (fiber S d).Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨hm,he⟩ := mem_filter.mp hv
    have hr : Rough z d := he ▸ tape_rough (hs hm)
    apply (fiber_bound hs d).trans
    exact (Nat.pow_le_pow_left (hr.card_bound K hn) _).trans
      (Nat.pow_le_pow_right (by positivity) hk)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

lemma tape_group (hs : S ⊆ tapes z N ι) (hk : Fintype.card ι ≤ K)
    (hD : D < (z+1)^K) (hd : ∀ v ∈ S, ∏ i, v i ≤ D)
    {w : ℕ → ℝ} (hw : ∀ d, 0 ≤ w d) :
    (∑ v ∈ S, w (∏ i, v i)) ≤ multiplicity K * ∑ d ∈ sift z D, w d := by
  have hu : ∀ v ∈ S, (∏ i, v i) ∈ sift z D :=
    fun v hv => mem_sift.mpr ⟨tape_pos (hs hv),hd v hv,tape_rough (hs hv)⟩
  rw [← sum_fiberwise_of_maps_to hu,mul_sum]
  refine sum_le_sum ?_
  intro d hd'
  have hb := tape_fiber_bound hs hk ((mem_sift.mp hd').2.1.trans_lt hD)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (hw d))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun x hx => le_of_eq (congrArg w (mem_filter.mp hx).2))

lemma tape_group_spread (hs : S ⊆ tapes z N ι) (hk : Fintype.card ι ≤ K)
    (hD : D < (z+1)^K) (hd : ∀ v ∈ S, ∏ i, v i ≤ D) (hP : D*R ≤ P)
    (X : ℕ) (F : ℕ → ℂ) :
    (∑ v ∈ S, ∑ e ∈ Icc 1 R, loss X F ((∏ i, v i)*e)) ≤
      (multiplicity K:ℝ)*spread X P F := by
  classical
  have hh (d : ℕ) : 0 ≤ ∑ e ∈ Icc 1 R, loss X F (d*e) := sum_nonneg fun _ _ => norm_nonneg _
  apply (tape_group hs hk hD hd hh).trans
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => hh d)).trans
      (spread_sum hP X F)) (by positivity)

lemma sift_card_le (hz : 1 ≤ z) (hD : z^4 ≤ D) :
    ((sift z D).card:ℝ) ≤ 4*D / log ((z:ℝ)+1) := by
  have h := rho_upper 0 hz (le_refl z) hD
  rw [zero_add] at h
  classical
  have he : Ioc 0 D = Icc 1 D := by ext; simp [Nat.lt_iff_add_one_le]
  rw [he] at h
  unfold rho at h
  rw [← sum_filter (p:=Rough z) (f:=fun _ => (1:ℝ)),sum_const,nsmul_eq_mul,mul_one] at h
  exact h

lemma tape_group_card (hs : S ⊆ tapes z N ι) (hk : Fintype.card ι ≤ K)
    (hD : D < (z+1)^K) (hd : ∀ v ∈ S, ∏ i, v i ≤ D)
    (hz : 1 ≤ z) (hD' : z^4 ≤ D) :
    (S.card:ℝ) ≤ (multiplicity K:ℝ) * (4*D / log ((z:ℝ)+1)) := by
  have h₁ := tape_group hs hk hD hd (w:=fun _ => (1:ℝ)) (fun _ => zero_le_one)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (sift_card_le hz hD') (by positivity))

lemma tape_group_mass (hs : S ⊆ tapes z N ι) (hk : Fintype.card ι ≤ K)
    (hD : D < (z+1)^K) (hd : ∀ v ∈ S, ∏ i, v i ≤ D)
    (hz : 1 ≤ log ((z:ℝ)+1)) :
    (∑ v ∈ S, 1/((∏ i, v i:ℕ):ℝ)) ≤ volume K := by
  have hu (v : ι → ℕ) (hv : v ∈ S) : log ((∏ i, v i:ℕ):ℝ) ≤ K*log ((z:ℝ)+1) := by
    have hp := tape_pos (hs hv)
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (hd v hv).trans hD.le)
  exact (tape_mass hz hs hu).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [one_le_exp (by norm_num : (0:ℝ)≤1)] : 1 ≤ 2*exp 1) hk)
    (exp_pos _).le)

structure Sizes (X z K R D M P : ℕ) (C : ℝ) : Prop where
  large : 1 < (X:ℝ)
  Cpos : 1 ≤ C
  Csmall : C ≤ X
  zpos : 2 ≤ z
  zlog : 1 ≤ log ((z:ℝ)+1)
  Dlower : z^4 ≤ D
  Dhigher : D < (z+1)^K
  Mlower : 1 ≤ M
  Mhigher : M ≤ X^2
  low : (D:ℝ)*M ≤ C*X
  high : C*X < ((D:ℝ)+1)*(M+1:ℝ)
  level : D*R ≤ P

def cost (X z K R D P : ℕ) (μ ν C : ℝ) (F : ℕ → ℂ) :=
  (multiplicity K:ℝ)*spread X P F +
  (μ*‖total X F‖ + ν*C)*volume K +
  (multiplicity K:ℝ) * (4*D / log ((z:ℝ)+1)) * remainder X R D μ C

theorem marked_bound (s : Sizes X z K R D M P C) (r : Rule z R μ ν u v)
    (h : Envelope X C F G) (hk : Fintype.card ι ≤ K) (hs : S ⊆ tapes z (X^2) ι) :
    ‖∑ x ∈ S, atFactor X (∏ i, x i) F (select z M)‖ ≤ cost X z K R D P μ ν C F := by
  let T := S.filter fun x => (∏ i, x i) ≤ D
  have ht : T ⊆ tapes z (X^2) ι := (filter_subset _ _).trans hs
  have hd : ∀ x ∈ T, ∏ i, x i ≤ D := fun _ hx => (mem_filter.mp hx).2
  have he : (∑ x ∈ T, atFactor X (∏ i, x i) F (select z M)) =
      ∑ x ∈ S, atFactor X (∏ i, x i) F (select z M) := by
    apply sum_subset (filter_subset _ _)
    intro x hx hh
    exact selected_zero h s.high (lt_of_not_ge fun h' => hh (mem_filter.mpr ⟨hx,h'⟩)) z
  rw [← he]
  have hz := s.zpos
  have hc := s.Cpos
  have hμ := r.pos
  have hν := r.err_pos
  have hD := s.Dlower
  have hp : 1 ≤ D := (by positivity : 0 < z^4).trans_le hD
  have h₁ := tape_group_spread ht hk s.Dhigher hd s.level X F
  have h₂ := tape_group_mass ht hk s.Dhigher hd s.zlog
  have h₃ := tape_group_card ht hk s.Dhigher hd (by omega) s.Dlower
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s:=T) (fun x hx => r.selected h s.large hc s.Csmall
    (tape_pos (ht hx)) hp s.Mlower s.low)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  unfold cost
  refine add_le_add (add_le_add h₁ ?_) (mul_le_mul_of_nonneg_right h₃ ?_)
  · apply le_trans _ (mul_le_mul_of_nonneg_left h₂
      (by positivity : 0 ≤ μ * ‖total X F‖ + ν*C))
    simp only [mul_sum,← mul_div_assoc,mul_one,le_refl]
  · unfold remainder
    positivity

theorem long_bound (s : Sizes X z K R D M P C) (r : Rule z R μ ν u v)
    (h : Envelope X C F G) (hk : k ≤ K) :
    ‖multilinear z (X^2) (k+1) F - multilinear z M (k+1) F‖ ≤
      ((k:ℝ)+1)*cost X z K R D P μ ν C F := by
  rw [marked s.Mlower s.Mhigher]
  apply (norm_sum_le _ _).trans
  have hu : (∑ _ : Fin (k+1), cost X z K R D P μ ν C F) =
      ((k:ℝ)+1)*cost X z K R D P μ ν C F := by simp
  rw [← hu]
  exact sum_le_sum (fun i _ => marked_bound s r h (by simpa using hk) (filter_subset _ _))


end Transfer
end Erdos470.Elementary
end
