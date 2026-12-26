import ClusterPairs

/-!
# Location of the products from a shifted pair

Excess and distance from the cube 16 m³ are controlled in both directions.
The final equality also records the smaller error term in their relation.
-/

open Filter Real Finset
open Erdos470.Smoothing
noncomputable section
namespace Erdos470.Elementary
namespace Transfer
namespace Cluster
open Abundance

variable {X H A B y w i j p q m n t u b : ℕ} {e C : ℝ} {k : ℕ → ℝ}

open _root_.PrimitiveWeird

def excessOf (n : ℕ) : ℕ := (∑ d ∈ n.divisors, d) - 2*n

structure Location (m H p q : ℕ) : Prop where
  family : Family m p q
  left : H < 4*m-2-p ∧ 4*m-2-p ≤ 3*H
  gap_lo : H < q-p
  gap_hi : q-p ≤ 5*H
  below : m*p*q < 16*m^3
  small : 10*H*excessOf (m*p*q) ≤ m^2
  large : m^2 ≤ 500*H*excessOf (m*p*q)
  near : 10*H*(16*m^3-m*p*q) ≤ m^3
  far : m^3 ≤ 250*H*(16*m^3-m*p*q)
  accurate : (16*m^3-m*p*q)+m*((4*m-2-p)*(q-(4*m-2))) =
    2*m*excessOf (m*p*q)+m*(3*(4*m-2)+4)

lemma exact_excess (hm : 0 < m) (hs : sigma m + 1 = 2*m) (hx : 2*sigma m = X)
    (hp : p.Prime) (hq : q.Prime) (h : _root_.PrimitiveWeird.Window X p q t u w b) :
    excessOf (m*p*q) = excess (sigma m) t u := by
  have h1 := h.linear
  have h2 := h.left
  have h3 := h.right
  have h4 := h.t_pos
  have hn := Nat.mul_pos (Nat.mul_pos hm hp.pos) hq.pos
  obtain ⟨hnpm,_,hqmp⟩ := fresh_prime (Nat.prime_def.mp hp)
    (Nat.prime_def.mp hq) hm (by omega) (by omega)
  have hd := ((canonical hm).adjoin_prime (Nat.prime_def.mp hp) hnpm).adjoin_prime
    (Nat.prime_def.mp hq) hqmp
  have htots : (adjoin q (adjoin p (divisors m))).sum =
      2*(m*p*q) + excess (sigma m) t u := by
    rw [sum_adjoin, sum_adjoin]
    exact total_identity hs hx h2 h3 (h.lower.trans h.upper)
  unfold excessOf
  rw [← sigma_mathlib hn,← hd.total hn,htots,Nat.add_sub_cancel_left]

lemma product_identity (hx : X+2=4*m) (hl : p+t=X) (hr : q=X+u) (hu : u ≤ t) :
    m*p*q+m*(4*X+4+X*(t-u)+t*u) = 16*m^3 := by
  have h1 : p*q + X*(t-u) + t*u = X*X := by
    rw [hr]
    have h := Nat.sub_add_cancel hu
    linarith only [congrArg (fun z => z*X) hl,congrArg (fun z => z*u) hl,
      congrArg (fun z => X*z) h]
  linarith only [congrArg (fun z => m*z) h1,congrArg (fun z => m*z*z) hx]

lemma scale_bounds (s : Abundance.Sizes X H A)
    (hu : u ≤ 2*H) (ht : t ≤ 3*H) (hl : A ≤ t-u) (hd : t-u ≤ 3*A) :
    (X:ℕ)*X ≤ 2000*(X*H*(t-u)) ∧ 1000*(X*H*(t-u)) ≤ 3*(X*X) ∧
    2700*(H*t*u) ≤ 6*(X*X) ∧ 10000*(X*H) ≤ X*X ∧ 10000*H ≤ X := by
  have ha : 1 ≤ A := by
    by_contra! h
    have : A = 0 := by omega
    have h₂ := s.a2
    rw [this] at h₂
    have := s.short
    omega
  have hm : A+1 ≤ 2*(t-u) := by omega
  have hx₂ : X ≤ 2000*H*(t-u) := by
    linarith only [s.a2,Nat.mul_le_mul_left (1000*H) hm]
  have hx₃ : 1000*H*(t-u) ≤ 3*X := by
    linarith only [s.a1,Nat.mul_le_mul_left (1000*H) hd]
  refine ⟨?_,?_,?_,?_,s.short⟩
  · linarith only [Nat.mul_le_mul_left X hx₂]
  · linarith only [Nat.mul_le_mul_left X hx₃]
  · linarith only [Nat.mul_le_mul_left H (Nat.mul_le_mul ht hu),s.cubic]
  · linarith only [Nat.mul_le_mul_left X s.short]

lemma shifted_location (s : Abundance.Sizes X H A) (hm : 4 ≤ m)
    (hs : sigma m + 1 = 2*m) (hx : 2*sigma m = X) (h : Centered X H A p q) :
    Location m H p q := by
  have hEq : X+2=4*m := by omega
  have hxs : 9*m^2 ≤ X*X := by
    linarith only [Nat.mul_self_le_mul_self (show 3*m ≤ X by omega)]
  have hxl : X*X ≤ 16*m^2 := by
    linarith only [Nat.mul_self_le_mul_self (show X ≤ 4*m by omega)]
  have hf := Family.of_close hm hs hx ⟨H,h.1,s.short,s.cubic⟩
  obtain ⟨⟨hp,hq,_,_,hp',hq',hgap,ht,hu,w,b,hw⟩,hlo,hhi⟩ := h
  let t := X-p
  let u := q-X
  obtain ⟨hl,hd,hprod,h₁,h₂⟩ := scale_bounds s hu ht hlo hhi
  have he := exact_excess (by omega) hs hx hp hq hw
  have hE : 2*(H*excessOf (m*p*q)) =
      X*H + X*H*(t-u) + 2*(H*t*u) := by
    rw [he,← hx]
    unfold excess t u
    rw [← hx]
    ring
  have hpq := product_identity (m:=m) hEq hw.left hw.right (hw.lower.trans hw.upper)
  have hB : m*p*q < 16*m^3 := by
    have hh : 0 < m*(4*X+4+X*(t-u)+t*u) := by positivity
    change m*p*q+m*(4*X+4+X*(t-u)+t*u) = _ at hpq
    omega
  have hB' : 16*m^3-m*p*q = m*(4*X+4+X*(t-u)+t*u) := by
    rw [← hpq,Nat.add_sub_cancel_left]
  refine ⟨hf,by omega,by omega,by omega,hB,?_,?_,?_,?_,?_⟩
  · unfold t u at hE
    linarith only [hE,hd,hprod,h₁,hxl,Nat.zero_le (m^2)]
  · unfold t u at hE
    linarith only [hE,hl,hxs,Nat.zero_le (m^2),Nat.zero_le (X*H), Nat.zero_le (H*(X-p)*(q-X))]
  · rw [hB']
    have h₃ : 4*H ≤ X*H := Nat.mul_le_mul_right _ (by omega)
    have hg : 10*H*(4*X+4+X*(t-u)+t*u) ≤ m^2 := by
      unfold t u
      linarith only [h₁,h₃,hprod,hd,hxl]
    linarith only [Nat.mul_le_mul_left m hg]
  · rw [hB']
    have hg : m^2 ≤ 250*H*(4*X+4+X*(t-u)+t*u) := by
      unfold t u
      linarith only [hxs,hl,Nat.zero_le (X*H),Nat.zero_le H,
        Nat.zero_le (H*(X-p)*(q-X)),Nat.zero_le (m^2)]
    linarith only [Nat.mul_le_mul_left m hg]
  · rw [hB',show 4*m-2=X by omega,he]
    unfold excess t u
    rw [← hx]
    ring

#print axioms shifted_location

end Cluster

end Transfer
end Erdos470.Elementary
end
