import ReciprocalSums.Descent.QuadraticPairs.Nodal

/-! Cancellation at equal radii on a nodal chart.  Either the sum or
the difference returns to the smooth part. No choice of a branch of a
logarithm or of a Tate uniformization is involved. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Odd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer Filter Finset IsUltrametricDist WeierstrassCurve
open ReciprocalSums.WeilPairing.FixedOdd.Node
open scoped Classical Topology

section Chords
variable {L:Type} [NormedField L] [CharZero L] {m a d l:L} {P Q:Points m}

theorem chord (h:Chart m a d l) (hp:P≠0) (hq:Q≠0) (hu:rawX P≠rawX Q) :
    (ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (P+Q)+ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d P+ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d Q-(1+l))*
     (ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d P-ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d Q)^2*d^3=(rawY P-rawY Q)^2:=by
  let x:=ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d P
  let y:=ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d Q
  let z:=ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (P+Q)
  obtain ⟨s,hs,hz⟩ : ∃s:L,s*(d*(x-y))=rawY P-rawY Q ∧ d*(z+x+y-(1+l))=s^2:=by
    unfold x y z
    cases P with
    | zero => exact (hp rfl).elim
    | some u v h₁=>
      cases Q with
      | zero=>exact (hq rfl).elim
      | some r t h₂=>
        change u≠r at hu
        let s:=(E m).slope u r v t
        have hx:=h.undo (Affine.Point.some u v h₁)
        have hy:=h.undo (Affine.Point.some r t h₂)
        change u=a+d*ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (Affine.Point.some u v h₁) at hx
        change r=a+d*ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (Affine.Point.some r t h₂) at hy
        refine ⟨s,?_,?_⟩
        · rw [show d*(ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (Affine.Point.some u v h₁)-
            ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (Affine.Point.some r t h₂))=u-r by linear_combination hy-hx]
          unfold s
          rw [Affine.slope_of_X_ne hu,div_mul_cancel₀ _ (sub_ne_zero.mpr hu)]; rfl
        have hz:=h.undo (Affine.Point.some u v h₁+Affine.Point.some r t h₂)
        rw [Affine.Point.add_of_X_ne hu] at hz ⊢
        change s^2+0*s-(-(1+m))-u-r=a+d*_ at hz
        linear_combination -hz-hx-hy+h.sum
  change (z+x+y-(1+l))*(x-y)^2*d^3=(rawY P-rawY Q)^2
  rw [←hs,mul_pow,mul_pow,←hz]
  ring

theorem chord_pair (h:Chart m a d l) (hp:P≠0) (hq:Q≠0) (hu:rawX P≠rawX Q) :
    let x:=ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d P
    let y:=ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d Q
    (ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (P+Q)+ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (P-Q))*(x-y)^2=
      2*((x+y)*(x*y+l)-2*(1+l)*x*y):=by
  have hx:rawX (-Q)=rawX Q:=by cases Q <;> rfl
  have hy:rawY (-Q)= -rawY Q:=by
    cases Q with
    | zero=>exact (neg_zero : -(0:L)=0).symm
    | some r s hrs=>exact neg_y m r s
  have hz:ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (-Q)=ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d Q:=by rw [ReciprocalSums.WeilPairing.FixedOdd.Node.projected,hx];rfl
  have h₁:=chord h hp hq hu
  have h₂:=chord h hp (neg_ne_zero.mpr hq) (by rw [hx];exact hu)
  rw [hz,hy,sub_neg_eq_add,←sub_eq_add_neg P Q] at h₂
  have h₃:=h.original hp
  have h₄:=h.original hq
  unfold node at h₃ h₄
  apply mul_left_cancel₀ (pow_ne_zero 3 h.scale)
  linear_combination h₁+h₂+2*h₃+2*h₄

lemma same_x (hp:P≠0) (hq:Q≠0) (hu:rawX P=rawX Q) : P=Q ∨ P= -Q:=by
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  cases P with
  | zero=>exact (hp rfl).elim
  | some x y h₁=>
    cases Q with
    | zero=>exact (hq rfl).elim
    | some u v h₂=>
      change x=u at hu
      subst u
      rfl
end Chords

variable {p:ℕ} [hp:Fact p.Prime]
variable {m:ℚ_[p]}
variable {P Q:Geom m} {U:Subgroup (Γ ℚ_[p])} {e:ℕ}
variable {x y z w a d l:(PadicAlgCl p)}

theorem clash (ho:p≠2) (hl:‖l‖<‖x‖) (hx:‖x‖<1) (hy:‖y‖=‖x‖)
    (h:(z+w)*(x-y)^2=2*((x+y)*(x*y+l)-2*(1+l)*x*y)) :
    1≤‖z‖ ∨ 1≤‖w‖:=by
  by_contra! he
  have hx':0<‖x‖:=(norm_nonneg _).trans_lt hl
  have h₁:‖1+l‖=1:=by
    have hh:‖-l‖<‖(1:(PadicAlgCl p))‖:=by rw [norm_neg,norm_one];exact hl.trans hx
    rw [←sub_neg_eq_add,gap hh,norm_one]
  have h₂:‖x+y‖≤‖x‖:=(norm_add_le_max _ _).trans (max_le le_rfl hy.le)
  have h₃:‖x*y+l‖<‖x‖:=by
    apply (norm_add_le_max _ _).trans_lt (max_lt _ hl)
    rw [norm_mul,hy]
    exact mul_lt_of_lt_one_right hx' hx
  have h₄:‖(x+y)*(x*y+l)‖<‖2*(1+l)*x*y‖:=by
    rw [norm_mul,norm_mul,norm_mul,norm_mul,h₁,two ho,one_mul,one_mul,hy]
    exact (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left h₃ hx')
  have heq:=congrArg norm h
  rw [norm_mul,norm_pow,norm_mul,gap' h₄,norm_mul,norm_mul,norm_mul,
    two ho,h₁,one_mul,one_mul,one_mul,hy] at heq
  have hzw:‖z+w‖<1:=(norm_add_le_max _ _).trans_lt (max_lt he.1 he.2)
  have hxy:‖x-y‖≤‖x‖:=(sub_max x y).trans (max_le le_rfl hy.le)
  have hh:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxy 2)
    (norm_nonneg (z+w))
  exact (hh.trans_lt (mul_lt_of_lt_one_left (pow_pos hx' 2) hzw)).ne
    (heq.trans (sq ‖x‖).symm)

theorem Cluster.collision (h:Cluster m a d l) (ho:p≠2) (hp:P≠0) (hq:Q≠0)
    (hl:‖l‖<‖ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d P‖) (hx:‖ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d P‖<1)
    (hy:‖ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d Q‖=‖ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d P‖) :
    Regular a d (P+Q) ∨ Regular a d (P-Q):=by
  by_cases hu:rawX P=rawX Q
  · rcases same_x hp hq hu with h'|h'
    · right;left;rw [h',sub_self]
    left;left;rw [h',neg_add_cancel]
  exact (clash ho hl hx hy (chord_pair h.coord hp hq hu)).imp Or.inr Or.inr

end ReciprocalSums.EllipticCurves.Tower.Binary.Odd
end
