module

public import Weird470.TransferGrowth

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}


variable {L D P : ℕ} {A W : ℝ}

def firstLevel (δ : ℝ) := 8/δ
def secondLevel (δ A : ℝ) (L : ℕ) := 4*exp (-A*L)/δ

lemma Setting.rule (t : Setting δ A K L) (hX : 1 < (X:ℝ)) (hz : 2 ≤ ⌊(X:ℝ)^δ⌋₊)
    (hl : δ*log (X:ℝ) ≤ log ((⌊(X:ℝ)^δ⌋₊:ℝ)+1)) :
    ∃ u v, Rule ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.01:ℝ)⌋₊
      (firstLevel δ / log (X:ℝ)) (secondLevel δ A L / log (X:ℝ)) u v := by
  have hδ := t.pos
  have hw := log_pos hX
  apply hasRule hz t.large t.length (floor_pow_upper hX t.cutoff)
  · rw [firstLevel,div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hl
  · rw [secondLevel,div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hl

lemma ev_rounding (ha : a ≤ 0.6) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, (⌊(X:ℝ)^(a+0.02:ℝ)⌋₊:ℝ) / (X:ℝ)^(0.65:ℝ) ≤ η := by
  filter_upwards [ev_pow_one,ev_ratio (by linarith : a+0.02 < (0.65:ℝ)) 1 hη] with X hx h
  rw [one_mul] at h
  exact (div_le_iff₀ (by positivity)).mpr ((Nat.floor_le (by positivity)).trans h)

def budget (K : ℕ) (δ μ ν C η : ℝ) :=
  η + K*((multiplicity K:ℝ)*η + (μ*η+ν*C)*volume K +
    (multiplicity K:ℝ)*(4/δ)*(C+μ*C^3)*η)

lemma remainder_le (_hX : 1 < (X:ℝ)) (hc : 1 ≤ C) (hμ : 0 ≤ μ)
    (hd : 1 ≤ D) (hp : D*R ≤ P)
    (hr : (P:ℝ) / (X:ℝ)^(0.65:ℝ) ≤ η) (hw : 1/log (X:ℝ) ≤ η) :
    (D:ℝ) * remainder X R D (μ/log (X:ℝ)) C ≤ (C+μ*C^3)*η := by
  have hD : (0:ℝ) < D := by positivity
  have h₁ : ((D:ℝ)*R)/(X:ℝ)^(0.65:ℝ) ≤ η :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hp) (by positivity)).trans hr
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C)
  have h₃ := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ μ*C^3)
  unfold remainder
  rw [mul_add,mul_div_cancel₀ _ hD.ne',add_mul]
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

lemma normalized_remainder (hX : 1 < (X:ℝ)) (hc : 1 ≤ C) (hμ : 0 ≤ μ)
    (hδ : 0 < δ) (hl : δ*log (X:ℝ) ≤ log ((z:ℝ)+1))
    (hd : 1 ≤ D) (hp : D*R ≤ P) (hr : (P:ℝ) / (X:ℝ)^(0.65:ℝ) ≤ η)
    (hw : 1/log (X:ℝ) ≤ η) (K : ℕ) :
    log (X:ℝ) * ((multiplicity K:ℝ) * (4*D / log ((z:ℝ)+1)) *
      remainder X R D (μ/log (X:ℝ)) C) ≤ (multiplicity K:ℝ)*(4/δ)*(C+μ*C^3)*η := by
  have hw' := log_pos hX
  have hh : log (X:ℝ) / log ((z:ℝ)+1) ≤ 1/δ := by
    rw [div_le_div_iff₀ ((mul_pos hδ hw').trans_le hl) hδ,one_mul,mul_comm]
    exact hl
  have hr' : 0 ≤ remainder X R D (μ/log (X:ℝ)) C := by unfold remainder; positivity
  have ha := mul_le_mul hh (remainder_le hX hc hμ hd hp hr hw)
    (mul_nonneg (by positivity : (0:ℝ) ≤ D) hr') (by positivity)
  have hha := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (multiplicity K:ℝ)*4)
  simp only [div_eq_mul_inv] at hha ⊢
  linarith only [hha]

lemma scaled_cost (s : Sizes X z K R D M P C) (hδ : 0 < δ)
    (hl : δ*log (X:ℝ) ≤ log ((z:ℝ)+1)) (hμ : 0 ≤ μ) (ν : ℝ)
    (hr : (P:ℝ) / (X:ℝ)^(0.65:ℝ) ≤ η) (hw : 1/log (X:ℝ) ≤ η)
    (ht : log (X:ℝ)*primeTail X C ≤ η)
    (hf : ‖total X F‖ ≤ η) (hs : spread X P F ≤ η/log (X:ℝ)) :
    log X * primeTail X C +
      log X * K * cost X z K R D P (μ/log X) (ν/log X) C F ≤
        budget K δ μ ν C η := by
  have hz := s.zpos
  have hD := (show 1 ≤ z^4 by exact one_le_pow₀ (by omega)).trans s.Dlower
  have hl' := normalized_remainder s.large s.Cpos hμ hδ hl hD s.level hr hw K
  have hW := log_pos s.large
  rw [mul_comm (log _) (K:ℝ),mul_assoc _ (log _),budget]
  apply add_le_add ht
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [cost,mul_add,mul_add]
  apply add_le_add _ hl'
  apply add_le_add
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact (le_div_iff₀ hW).mp hs) (by positivity)
  · have hV : 0 ≤ volume K := by unfold volume; positivity
    rw [← mul_assoc,mul_add,← mul_assoc,← mul_assoc _ _ C,mul_div_cancel₀ _ hW.ne',
      mul_div_cancel₀ _ hW.ne']
    exact mul_le_mul_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_left hf hμ) _) hV

theorem volume_le (K : ℕ) : volume K ≤ exp (3*K) := by
  have he : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  unfold volume
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he (exp_pos _).le) K)
    (exp_pos _).le).trans_eq
  rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

lemma Setting.small_level (t : Setting δ A K L) (hc : 1 ≤ C) :
    budget K δ (firstLevel δ) (secondLevel δ A L) C 0 ≤
      2*C*exp (5*K-A*L) := by
  have hk := t.number
  have hδ := t.pos
  have h₁ : secondLevel δ A L = 2*K*exp (-A*L) := by
    rw [secondLevel,div_eq_iff hδ.ne']
    linear_combination -2*exp (-A*L)*hk
  have h₂ : (K:ℝ) ≤ exp K := by linarith only [add_one_le_exp (K:ℝ)]
  calc
    _ = (2*C)*((K:ℝ)*K)*exp (-A*L)*volume K := by rw [budget,h₁]; ring
    _ ≤ (2*C)*(exp K*exp K)*exp (-A*L)*exp (3*K) := by
      have hv := volume_le K
      have hp : 0 ≤ volume K := by unfold volume; positivity
      gcongr
    _ = _ := by
      simp only [mul_assoc,← Real.exp_add]
      congr 3
      ring

lemma choose_setting (hc : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ A : ℝ) (K L : ℕ), Setting δ A K L ∧
      budget K δ (firstLevel δ) (secondLevel δ A L) C 0 < ε := by
  let A := 20000 + 2*C/ε
  have hA : 1 ≤ A := by
    unfold A
    linarith only [show 0 ≤ 2*C/ε by positivity]
  let L := ⌈40+16*exp A⌉₊
  have hL : 40+16*exp A ≤ L := Nat.le_ceil _
  have hl : (1:ℝ) ≤ L := by linarith only [hL,exp_pos A]
  let K := 4000*L
  have hk : (K:ℝ) = 4000*L := by simp [K]
  have hk' : (4000:ℝ) ≤ K := by linarith
  have hK : 1 ≤ K := by exact_mod_cast (show (1:ℝ) ≤ K by linarith)
  let δ := 2/(K:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have t : Setting δ A K L := by
    refine ⟨?_,hδ,mul_div_cancel₀ _ (by positivity),hK,?_,hA,hL⟩
    · exact (div_le_iff₀ (by positivity : (0:ℝ)<K)).mpr (by linarith only [hk'])
    · unfold δ
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      push_cast
      linarith only [hk]
  refine ⟨δ,A,K,L,t,(t.small_level hc).trans_lt ?_⟩
  have hh : 2*C/ε ≤ A*L-5*K := by
    have he : 2*C/ε ≤ 2*C/ε*L :=
      le_mul_of_one_le_right (by positivity) hl
    unfold A
    linarith only [he,hk]
  have hur : 2*C/ε < exp (A*L-5*K) :=
    by linarith only [hh,add_one_le_exp (A*L-5*K)]
  rw [← neg_sub, Real.exp_neg,← div_eq_mul_inv, div_lt_iff₀ (by positivity),mul_comm ε]
  exact (div_lt_iff₀ hε).mp hur

lemma choose_budget (hc : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ A : ℝ) (K L : ℕ) (η : ℝ), Setting δ A K L ∧ 0 < η ∧
      budget K δ (firstLevel δ) (secondLevel δ A L) C η ≤ ε := by
  obtain ⟨δ,A,K,L,t,h⟩ := choose_setting hc hε
  let f := fun y => budget K δ (firstLevel δ) (secondLevel δ A L) C y
  have hf : Continuous f := by unfold f budget; fun_prop
  have hh : ∀ᶠ y in nhdsWithin (0:ℝ) (Set.Ioi 0), f y < ε :=
    (hf.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually (gt_mem_nhds h)
  have hh' : ∀ᶠ y in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < y := self_mem_nhdsWithin
  obtain ⟨η,hη,he⟩ := (hh'.and hh).exists
  exact ⟨δ,A,K,L,η,t,hη,he.le⟩

/-- For tests with controlled progression errors the large factors
may all be removed, uniformly in a whole range of thresholds. -/
theorem transfer (hc : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (K : ℕ) (η : ℝ), 0 < δ ∧ δ ≤ 0.001 ∧ (K:ℝ)*δ = 2 ∧
    1 ≤ K ∧ 0 < η ∧
    ∀ a : ℝ, 0.35 ≤ a → a ≤ 0.6 →
    ∀ᶠ X : ℕ in atTop, ∀ (F : ℕ → ℂ) (G : ℕ → ℝ),
      Envelope X C F G → ‖total X F‖ ≤ η →
      spread X ⌊(X:ℝ)^(a+0.02)⌋₊ F ≤ η/log (X:ℝ) →
      ‖against X F - combined X ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(1-a)⌋₊ K F‖ ≤ ε := by
  obtain ⟨δ,A,K,L,η,t,hη,hb⟩ := choose_budget hc hε
  refine ⟨δ,K,η,t.pos,t.small,t.number,t.k,hη,?_⟩
  intro a ha ha'
  filter_upwards [t.ev_located hc,t.ev_sizes hc ha ha',ev_floor_log t.pos,ev_primeTail hc hη,
      ev_rounding ha' hη,ev_log (1/η)] with X h s hl ht hr hw
  intro F G hf hm hs
  obtain ⟨u,v,r⟩ := t.rule h.hx h.hz hl.2
  have hw' : 1/log (X:ℝ) ≤ η := by
    rw [div_le_iff₀ (log_pos h.hx),mul_comm]
    exact (div_le_iff₀ hη).mp hw
  have hμ : 0 ≤ firstLevel δ := div_nonneg (by norm_num) t.pos.le
  exact (reduction h s r hf).trans ((scaled_cost s t.pos hl.2 hμ _ hr hw' ht hm hs).trans hb)


end Transfer
end Erdos470.Elementary
end
