module

public import Weird470.TransferDefs

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}


def atFactor {V : Type} [AddCommMonoid V] [Module ℝ V]
    (X d : ℕ) (f : ℕ → V) (w : ℕ → ℝ) :=
  ∑ r ∈ sample X, w r • f (d*r)

lemma progression_id {V : Type} [AddCommMonoid V] {f : ℕ → V}
    (hf : ∀ n, n ∉ sample X → f n = 0) (hd : 1 ≤ d) (e : ℕ) :
    (∑ r ∈ sample X with e ∣ r, f (d*r)) =
      ∑ n ∈ sample X with d*e ∣ n, f n := by
  let S := (sample X).filter (fun r => e ∣ r)
  let T := S.filter (fun r => d*r ∈ sample X)
  have he : (∑ r ∈ T, f (d*r)) = (∑ r ∈ S, f (d*r)) := by
    apply sum_subset (filter_subset _ _)
    intro r hr hn
    exact hf _ (fun h => hn (mem_filter.mpr ⟨hr,h⟩))
  rw [← he]
  refine sum_bij (fun r _ => d*r) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    obtain ⟨hs,hm⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hm,Nat.mul_dvd_mul_left d (mem_filter.mp hs).2⟩
  · intro r _ t _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro n hn
    obtain ⟨hm,u,rfl⟩ := mem_filter.mp hn
    rw [mul_assoc] at hm ⊢
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hm
    refine ⟨e*u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,dvd_mul_right _ _⟩,hm⟩,rfl⟩
    · exact Nat.pos_of_mul_pos_left hp
    · exact (Nat.le_mul_of_pos_left _ hd).trans hu

lemma atFactor_id {V : Type} [AddCommMonoid V] [Module ℝ V] {f : ℕ → V}
    (hf : ∀ n, n ∉ sample X → f n = 0) (hd : 1 ≤ d) (c : ℕ → ℝ) :
    atFactor X d f (divisorSum R c) =
      ∑ e ∈ Icc 1 R, c e • (∑ n ∈ sample X with d*e ∣ n, f n) := by
  simp only [atFactor,divisorSum,sum_smul,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e _
  rw [← sum_filter,← progression_id hf hd e,smul_sum,sum_filter]
  simp [ite_smul]

lemma Envelope.Gzero (h : Envelope X C F G) (hX : 1 < (X:ℝ)) (hc : C ≤ X)
    (n : ℕ) (hn : n ∉ sample X) : G n = 0 := by
  by_contra he
  obtain ⟨ha,hb⟩ := h.bounds _ he
  apply hn
  rw [sample,mem_Ioc]
  constructor
  · by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',Nat.cast_zero,mul_zero] at ha
    linarith
  · have hh := hb.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [← sq] at hh
    exact_mod_cast hh

lemma Envelope.divisor_upper (h : Envelope X C F G) (hX : 1 < (X:ℝ)) (hc : C ≤ X)
    (hd : 1 ≤ d) {c : ℕ → ℝ} (hu : average R c ≤ μ)
    (hm : (∑ e ∈ Icc 1 R, |c e|) ≤ R) (hp : 0 ≤ μ) :
    atFactor X d G (divisorSum R c) ≤
    μ*C/d + R*(C/(X:ℝ)^(0.65:ℝ)) := by
  let S := ∑ n ∈ sample X, G n
  have hS : 0 ≤ S := sum_nonneg (fun n _ => h.nonneg _)
  have h₀ : 0 ≤ C := hS.trans h.mass
  have h₁ : average R c * S/d ≤ μ*C/d := by
    exact div_le_div_of_nonneg_right (mul_le_mul hu h.mass hS hp) (by positivity)
  have he : atFactor X d G (divisorSum R c) - average R c * S/d =
      ∑ e ∈ Icc 1 R, c e * ((∑ n ∈ sample X with d*e ∣ n, G n) - S/(d*e:ℕ)) := by
    rw [atFactor_id (h.Gzero hX hc) hd,average,sum_mul,sum_div,← sum_sub_distrib]
    apply sum_congr rfl
    intro e he
    have he' := (mem_Icc.mp he).1
    rw [Nat.cast_mul,smul_eq_mul]
    ring
  have h₂ : atFactor X d G (divisorSum R c) - average R c * S/d ≤ R*(C/(X:ℝ)^(0.65:ℝ)) := by
    rw [he]
    apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ C/(X:ℝ)^(0.65:ℝ)))
    rw [sum_mul]
    refine sum_le_sum ?_
    intro e he'
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (h.exact_count _ (Nat.mul_pos hd (mem_Icc.mp he').1)) (abs_nonneg _)
  linarith only [h₁,h₂]

lemma atFactor_compare (h : Envelope X C F G) {w v : ℕ → ℝ} (d : ℕ)
    (hv : ∀ r, |w r| ≤ v r) :
    ‖atFactor X d F w‖ ≤ atFactor X d G v := by
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro r _
  rw [norm_smul,Real.norm_eq_abs,smul_eq_mul]
  exact mul_le_mul (hv r) (h.cover _) (norm_nonneg _) ((abs_nonneg _).trans (hv _))

lemma atFactor_sub {w v : ℕ → ℝ} :
    atFactor X d F w - atFactor X d F v = atFactor X d F (fun r => w r - v r) := by
  simp only [atFactor,sub_smul,sum_sub_distrib]

structure Rule (z R : ℕ) (μ ν : ℝ) (u v : ℕ → ℝ) : Prop where
  upper : ∀ n, rho z n ≤ divisorSum R u n
  error : ∀ n, divisorSum R u n - rho z n ≤ divisorSum R v n
  mass : (∑ e ∈ Icc 1 R, |u e|) ≤ R
  err_mass : (∑ e ∈ Icc 1 R, |v e|) ≤ R
  bound : ∀ e, |u e| ≤ 1
  mean : |average R u| ≤ μ
  err_mean : average R v ≤ ν
  err_pos : 0 ≤ ν

variable {u v : ℕ → ℝ}

lemma Rule.pos (r : Rule z R μ ν u v) : 0 ≤ μ := (abs_nonneg _).trans r.mean

lemma Rule.upper_R (r : Rule z R μ ν u v) (h : Envelope X C F G)
    (hX : 1 < (X:ℝ)) (hc : C ≤ X) (hd : 1 ≤ d) :
    atFactor X d G (rho z) ≤ μ*C/d + R*(C/(X:ℝ)^(0.65:ℝ)) := by
  refine le_trans ?_ (h.divisor_upper hX hc hd ((le_abs_self _).trans r.mean) r.mass r.pos)
  refine sum_le_sum ?_
  intro i _
  exact mul_le_mul_of_nonneg_right (r.upper i) (h.nonneg _)

lemma Rule.err_R (r : Rule z R μ ν u v) (h : Envelope X C F G)
    (hX : 1 < (X:ℝ)) (hc : C ≤ X) (hd : 1 ≤ d) :
    ‖atFactor X d F (rho z) - atFactor X d F (divisorSum R u)‖ ≤
      ν*C/d + R*(C/(X:ℝ)^(0.65:ℝ)) := by
  rw [norm_sub_rev,atFactor_sub]
  refine le_trans (atFactor_compare h d (v:=divisorSum R v) ?_)
    (h.divisor_upper hX hc hd r.err_mean r.err_mass r.err_pos)
  intro i
  rw [abs_of_nonneg (sub_nonneg.mpr (r.upper i))]
  exact r.error i

lemma Rule.inner (r : Rule z R μ ν u v) (h : Envelope X C F G)
    (hX : 1 < (X:ℝ)) (hc : C ≤ X) (hd : 1 ≤ d) :
    ‖atFactor X d F (divisorSum R u)‖ ≤
      (∑ e ∈ Icc 1 R, loss X F (d*e)) + μ*‖total X F‖/d := by
  have he : atFactor X d F (divisorSum R u) - average R u • (total X F / d) =
      ∑ e ∈ Icc 1 R, u e • (progression X F (d*e) - total X F/(d*e:ℕ)) := by
    rw [atFactor_id (fun n hn => h.zero hX hc hn) hd,average,sum_smul,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro e _
    simp only [smul_sub,Nat.cast_mul,Complex.real_smul,Complex.ofReal_div,
      Complex.ofReal_natCast,progression]
    ring
  apply (norm_le_norm_sub_add _ (average R u • (total X F / d))).trans
  rw [he,norm_smul,Real.norm_eq_abs,norm_div,Complex.norm_natCast,← mul_div_assoc]
  apply add_le_add _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right r.mean (norm_nonneg _)) (by positivity))
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro e _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (r.bound e)

lemma Rule.full (r : Rule z R μ ν u v) (h : Envelope X C F G)
    (hX : 1 < (X:ℝ)) (hc : C ≤ X) (hd : 1 ≤ d) :
    ‖atFactor X d F (rho z)‖ ≤
      (∑ e ∈ Icc 1 R, loss X F (d*e)) + (μ*‖total X F‖+ν*C)/d + R*(C/(X:ℝ)^(0.65:ℝ)) := by
  have he := (norm_le_norm_sub_add (atFactor X d F (rho z)) (atFactor X d F (divisorSum R u))).trans
    (add_le_add (r.err_R h hX hc hd) (r.inner h hX hc hd))
  exact he.trans_eq (by ring)

lemma hasRule {L : ℕ} {A : ℝ} (hz : 2 ≤ z) (ha : 1 ≤ A)
    (hL : 40+16*exp A ≤ L) (hR : z^(20*L) ≤ R)
    (hu : 8/log ((z:ℝ)+1) ≤ μ) (hv : 4*exp (-A*L)/log ((z:ℝ)+1) ≤ ν) :
    ∃ u v, Rule z R μ ν u v := by
  have hl : 1 ≤ L := by
    have hr : (1:ℝ) ≤ L := by linarith [exp_pos A]
    exact_mod_cast hr
  obtain ⟨u,v,b⟩ := Brun.pack (by omega : 1 ≤ z) ha hL
  have w := b.weights hz hl ha hR
  have hp := Brun.primeSet_primesLE z
  refine ⟨_,_,w.upper,w.error,w.mass,w.err_mass,?_,?_,w.err_mean.trans hv,?_⟩
  · intro e
    rw [Brun.encode]
    split
    · rename_i h
      obtain ⟨S,hS,rfl⟩ := mem_image.mp h
      rw [Brun.factors (hp.sub (mem_powerset.mp hS))]
      exact b.sizeU _ (mem_powerset.mp hS)
    · simp
  · have hm := (Nat.le_mul_of_pos_right (z^(4*L+6)) (by omega : 0 < z)).trans
        (Brun.pack_range hz hl hR)
    have hn := hp.nonneg.trans (b.bracket.bounds hp).1
    have ht : 0 ≤ average R (Brun.encode z.primesLE u) := by
      rw [Brun.encode_mean hp b.supU hm]
      exact hn
    rw [abs_of_nonneg ht]
    exact w.mean.trans hu
  · exact (div_nonneg (by positivity) (log_nonneg (by simp))).trans hv


end Transfer
end Erdos470.Elementary
end
