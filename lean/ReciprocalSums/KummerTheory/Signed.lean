import ReciprocalSums.CMForms.CMNeighbour

/-! One ordinate sign for the entire prime-to-q subgroup of an
actual q-neighbour. The sign is chosen on the analytic mark, never on
individual specializations. The arithmetic Frobenius here is the map on
residue points; no lift of it on the global family is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ReciprocalSums.ComplexMultiplication.Analytic.Frame
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.CM.RealSlope
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.Diophantine.Division
open ReciprocalSums.ComplexMultiplication.Norm (Cover)
open ReciprocalSums.Frobenius ReciprocalSums.Selmer WeierstrassCurve PeriodPair
open scoped Classical

variable {ι : AA →+* ℂ} {L M R : PeriodPair} {a b : ℂ}
  {k : Type} [Field k] {ρ : ZI →+* k} {q : ℕ}

/-- This comparison does not divide by two. If y=-y, the two
possible signs coincide and the point by itself fixes no sign. -/
theorem one_sign {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (F G : X →+ Y) (S : X → Prop) (hs : ∀ x y, S x → S y → S (x+y))
    (h : ∀ x, S x → F x=G x ∨ F x= -G x) :
    (∀ x, S x → F x=G x) ∨ (∀ x, S x → F x= -G x) := by
  by_cases ha : ∀ x, S x → F x=G x
  · exact Or.inl ha
  right
  push Not at ha
  obtain ⟨x,hx,hne⟩ := ha
  have ex := (h x hx).resolve_left hne
  intro y hy
  rcases h y hy with ey|ey
  · rcases h (x+y) (hs x y hx hy) with e|e
    · rw [map_add,map_add,ey] at e
      exact (hne (add_right_cancel e)).elim
    · rw [map_add,map_add,neg_add,ex] at e
      exact add_left_cancel e
  · exact ey

def PrimeGrid (q : ℕ) (t : grid L) : Prop :=
  ∃ n : ℕ, ¬q∣n ∧ n • (t:ℂ)∈L.lattice

theorem prime_sum [Fact q.Prime] (x y : grid L) (hx : PrimeGrid q x)
    (hy : PrimeGrid q y) : PrimeGrid q (x+y) := by
  obtain ⟨i,hi,h⟩ := hx
  obtain ⟨j,hj,g⟩ := hy
  refine ⟨i*j,fun he => ((Fact.out : q.Prime).dvd_mul.mp he).elim hi hj,?_⟩
  change (i*j) • ((x:ℂ)+(y:ℂ))∈L.lattice
  rw [smul_add,mul_comm i j,mul_smul,mul_comm j i,mul_smul]
  exact L.lattice.add_mem (L.lattice.toAddSubgroup.nsmul_mem h j)
    (L.lattice.toAddSubgroup.nsmul_mem g i)

def reverseMark (A : Frame ι L a b) : Frame ι L a b where
  D := {A.D with r := -A.D.r, sq := by rw [neg_sq,A.D.sq]}
  μ := A.μ
  eq := A.eq

theorem reverse_table (A : Frame ι L a b) (z : grid L) :
    A.reverseMark.D.table ι A.reverseMark.eq z= -A.D.table ι A.eq z := by
  let g := pointHom ι (m:=A.μ) (n:=WP.lam L a b) A.eq
  apply onPoints_injective ι (m:=A.μ) (n:=WP.lam L a b) A.eq
  change g (A.reverseMark.D.table ι A.reverseMark.eq z)=g (-A.D.table ι A.eq z)
  have h : g (A.reverseMark.D.table ι A.reverseMark.eq z)=A.reverseMark.D.point z :=
    A.reverseMark.D.square ι A.reverseMark.eq z
  have h' : g (A.D.table ι A.eq z)=A.D.point z := A.D.square ι A.eq z
  rw [map_neg,h,h']
  by_cases hz : (z:ℂ)∈L.lattice
  · rw [A.D.zero_iff.mpr hz,A.reverseMark.D.zero_iff.mpr hz,neg_zero]
  rw [A.reverseMark.D.off hz,A.D.off hz,Affine.Point.neg_some,Affine.Point.some.injEq,neg_y]
  refine ⟨rfl,?_⟩
  simp only [ReciprocalSums.ComplexMultiplication.Analytic.Mark.y,reverseMark,mul_neg,div_neg]

private theorem carry_x {m : AA} {u : k} {P : Points m} {Q : Points u}
    (h : Carries ρ P Q) (hn : Q≠0) : Sp ρ (xc P) (xc Q) := by
  obtain ⟨v,hv,hr,rfl,rfl⟩ := h
  have hz : (drop ρ ∘ v) 2≠0 := by
    intro he
    apply hn
    unfold Good.toPoint
    rw [Projective.Point.toAffine_of_Z_eq_zero he]
    rfl
  have hz' : (inc ρ ∘ v) 2≠0 := by
    intro he
    have hw : v 2=0 := Subtype.ext he
    exact hz (by rw [Function.comp_apply,hw,map_zero])
  unfold Good.toPoint
  rw [Projective.Point.toAffine_of_Z_ne_zero hv hz',Projective.Point.toAffine_of_Z_ne_zero hr hz]
  exact spDiv (spec ρ (v 0)) (spec ρ (v 2)) hz

private theorem x_sign {u : k} {P Q : Points u} (hp : P≠0) (hq : Q≠0)
    (he : xc P=xc Q) : P=Q ∨ P= -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some x' y' h' => exact (Affine.Point.X_eq_iff (h₁:=h) (h₂:=h')).mp he

variable [Fact q.Prime] [CharP k q]

def qFrob (q : ℕ) [Fact q.Prime] [CharP k q] (u : k) : Points u →+ Points (u^q) :=
  pointHom (frobenius k q) (m:=u) (n:=u^q) rfl

theorem xc_qFrob {u : k} (P : Points u) : xc (qFrob q u P)=(xc P)^q := by
  cases P with
  | zero => exact (one_pow q).symm
  | some => rfl

/-- Exact equality of points under reduction, including both y and infinity. -/
def Signed (ρ : ZI →+* k) (q : ℕ) [Fact q.Prime] [CharP k q]
    (A : Frame ι L a b) (B : Frame ι M a b) (C : Cover L M (ZMod q)) : Prop :=
  Clean ρ B.μ ∧ ∃ u : k, Sp ρ A.μ u ∧ Sp ρ B.μ (u^q) ∧
  ∀ t : grid L, PrimeGrid q t → ∃ P : Points u,
    Carries ρ (A.D.table ι A.eq t) P ∧
    Carries ρ (B.D.table ι B.eq (ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu.forward C t)) (qFrob q u P)

private theorem old_away (A : Frame ι L a b) (C : Cover L M (ZMod q))
    {t : grid L} (ht : PrimeGrid q t) (hn : (t:ℂ)∉L.lattice) : (t:ℂ)∉M.lattice := by
  intro hm
  obtain ⟨n,hq,hn'⟩ := ht
  have hq' := (A.D.order ι A.eq t q).mpr (ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu.mult_period C hm)
  have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hq')
    (addOrderOf_dvd_of_nsmul_eq_zero ((A.D.order ι A.eq t n).mpr hn'))
  rw [((Fact.out : q.Prime).coprime_iff_not_dvd.mpr hq).gcd_eq_one] at hd
  have hz := addOrderOf_nsmul_eq_zero (A.D.table ι A.eq t)
  rw [Nat.eq_one_of_dvd_one hd,one_smul] at hz
  exact hn ((A.D.zero ι A.eq t).mp hz)

open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu in
theorem signed_child (hq : 2<q) (A : Frame ι L a b) (ha : Clean ρ A.μ)
    (l : Option (ZMod q))
    (hf : ∀ t : AA, ∀ y : k, Sp ρ t y → Sp ρ (A.child l t) (y^q)) :
    ∃ B : Frame ι (neighbour L l) a b, B.μ=A.child l A.μ ∧
      Signed ρ q A B (A.coverRay l) := by
  let C := A.coverRay l
  obtain ⟨B,hb,hlink⟩ := A.actual_child l hq
  obtain ⟨u,hu,hu'⟩ := ha.1
  have hm : Sp ρ B.μ (u^q) := hb.symm ▸ hf A.μ u hu'
  have hc : Clean ρ B.μ := by
    refine ⟨⟨u^q,pow_ne_zero _ hu,hm⟩,1-u^q,?_,spSub (Sp.one ρ) hm⟩
    have hi : u≠1 := fun he => ha.2.equiv (spSub (Sp.one ρ) hu') (by rw [he,sub_self])
    exact sub_ne_zero.mpr ((map_ne_one_iff (frobenius k q) (frobenius k q).injective).mpr hi).symm
  obtain ⟨f,hf'⟩ := old_group hq ha hu'
  obtain ⟨g,hg⟩ := old_group hq hc hm
  let F := g.comp ((B.D.table ι B.eq).comp (forward C))
  let G := (qFrob q u).comp (f.comp (A.D.table ι A.eq))
  have signs (z : grid L) (hz : PrimeGrid q z) : F z=G z ∨ F z= -G z := by
    let P := A.D.table ι A.eq z
    let Q := B.D.table ι B.eq (forward C z)
    change g Q=qFrob q u (f P) ∨ g Q= -qFrob q u (f P)
    by_cases he : (z:ℂ)∈L.lattice
    · have hp : P=0 := (A.D.zero ι A.eq z).mpr he
      have hq' : Q=0 := (B.D.zero ι B.eq (forward C z)).mpr (C.le he)
      left
      simp only [hp,hq',map_zero]
    have he' : (z:ℂ)∉(neighbour L l).lattice := old_away A C hz he
    have hp : P≠0 := fun h => he ((A.D.zero ι A.eq z).mp h)
    have hq' : Q≠0 := fun h => he' ((B.D.zero ι B.eq (forward C z)).mp h)
    obtain ⟨n,hn,ht⟩ := hz
    have hfp : f P≠0 := fun h => hp (injects_old hq ha hu' hf' hn
      ((A.D.order ι A.eq z n).mpr ht) h)
    have hgq : g Q≠0 := fun h => hq' (injects_old hq hc hm hg hn
      ((B.D.order ι B.eq (forward C z) n).mpr (C.le ht)) h)
    have hqf : qFrob q u (f P)≠0 := fun h => hfp
      (onPoints_injective (frobenius k q) (m:=u) (n:=u^q) rfl (h.trans (map_zero (qFrob q u)).symm))
    have hv : xc Q=A.child l (xc P) := ι.injective
      ((B.D.abscissa ι B.eq (forward C z) he').trans
        (hlink z he' (xc P) (A.D.abscissa ι A.eq z he)).symm)
    apply x_sign hgq hqf
    rw [xc_qFrob]
    apply (carry_x (hg Q) hgq).unique
    rw [hv]
    exact hf _ _ (carry_x (hf' P) hfp)
  rcases one_sign F G (PrimeGrid q) prime_sum signs with h|h
  · refine ⟨B,hb,hc,u,hu',hm,?_⟩
    intro t ht
    refine ⟨_,hf' (A.D.table ι A.eq t),?_⟩
    have e : g (B.D.table ι B.eq (forward C t))=qFrob q u (f (A.D.table ι A.eq t)) := h t ht
    rw [←e]
    exact hg _
  · refine ⟨B.reverseMark,hb,hc,u,hu',hm,?_⟩
    intro t ht
    refine ⟨_,hf' (A.D.table ι A.eq t),?_⟩
    have e : g (B.D.table ι B.eq (forward C t))= -qFrob q u (f (A.D.table ι A.eq t)) := h t ht
    have z := hg (-B.D.table ι B.eq (forward C t))
    rw [map_neg,e,neg_neg] at z
    rw [reverse_table]
    exact z

/-- Actual CM input, with no assumption of a power law on abscissae. -/
theorem signed_cm [IsAlgClosed k] (hq : 2<q) (A : Frame ι L a b) (ha : Clean ρ A.μ)
    {p u c n d : ℕ} {ω : ℂ} (he : d^2+p=4*u*c)
    (hw : ω^2+(d:ℂ)*ω+(u:ℂ)*c=0)
    (hwL : ∀ z∈L.lattice, (n:ℂ)*ω*z∈L.lattice)
    (hi : ¬IsSquare (-(p:ZMod q))) (hn : ¬q∣n) (l : Option (ZMod q)) :
    ∃ B : Frame ι (neighbour L l) a b, B.μ=A.child l A.μ ∧
      Signed ρ q A B (A.coverRay l) := by
  apply signed_child hq A ha l
  intro t y hy
  obtain ⟨m,_,hm⟩ := ha.1
  apply ReciprocalSums.ComplexMultiplication.Norm.frobenius hm hy
  exact fun i h => A.q_inverse hq ha he hw hwL hi hn (A.axis l i)
    (A.axis_nonzero _ h) (A.torsion _)

private theorem moved {β β' : AA} {u : k} {σ : GI} (hi : Inertia ρ σ) (h : σ β=β')
    {P : Points β} {Q : Points u} (hp : Carries ρ P Q) :
    Carries ρ (onPoints σ.toRingHom (m:=β) (n:=β') h P) Q := by
  obtain ⟨v,hv,hr,rfl,rfl⟩ := hp
  choose w hw hw' using fun i => lift_entry
    ((spec ρ (v i)).transfer (σ:=σ) (RingHom.id k) hi)
  have he : inc ρ ∘ w = σ.toRingHom ∘ (inc ρ ∘ v) := funext hw
  have he' : drop ρ ∘ w = drop ρ ∘ v := funext hw'
  obtain ⟨h₁,h₂⟩ := project_map σ.toRingHom (u:=β) (v:=β') h hv
  exact ⟨w,by rw [he];exact h₁,by rw [he'];exact hr,by rw [he];exact h₂,by rw [he']⟩

theorem old_lift {m d : AA} {u : k} {σ : GI} (hq : 2<q) (hd : Clean ρ d)
    (hs : Sp ρ d u) (hg : Inertia ρ σ) (h : σ m=d)
    {P : Points m} {Q : Points d} {R : Points u} (hp : Carries ρ P R) (hr : Carries ρ Q R)
    {n : ℕ} (hn : ¬q∣n) (hP : n • P=0) (hQ : n • Q=0) :
    onPoints σ.toRingHom (m:=m) (n:=d) h P=Q := by
  let G := pointHom σ.toRingHom (m:=m) (n:=d) h
  obtain ⟨f,hf⟩ := old_group hq hd hs
  have hx : f (G P)=f Q := ((hf (G P)).unique (moved hg h hp)).trans (hr.unique (hf Q))
  change G P=Q
  apply sub_eq_zero.mp
  exact injects_old hq hd hs hf hn
    (by rw [smul_sub,←map_nsmul,hP,map_zero,hQ,sub_zero]) (by rw [map_sub,hx,sub_self])

open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu in
theorem Signed.inertia {A : Frame ι L a b} {B : Frame ι M a b} {D : Frame ι R a b}
    {C : Cover L M (ZMod q)} {E : Cover L R (ZMod q)}
    (hB : Signed ρ q A B C) (hD : Signed ρ q A D E)
    (hq : 2<q) {σ : GI} (hg : Inertia ρ σ) (he : σ B.μ=D.μ)
    (t : grid L) (ht : PrimeGrid q t) :
    onPoints σ.toRingHom (m:=B.μ) (n:=D.μ) he (B.D.table ι B.eq (forward C t))=
      D.D.table ι D.eq (forward E t) := by
  obtain ⟨_,u,hu,_,h⟩ := hB
  obtain ⟨hd,v,hv,hs,h'⟩ := hD
  have he' : v=u := hv.unique hu
  subst v
  obtain ⟨P,hp,hp'⟩ := h t ht
  obtain ⟨Q,hr,hr'⟩ := h' t ht
  have e := hr.unique hp
  subst Q
  obtain ⟨n,hn,hz⟩ := ht
  exact old_lift hq hd hs hg he hp' hr' hn
    ((B.D.order ι B.eq (forward C t) n).mpr (C.le hz))
    ((D.D.order ι D.eq (forward E t) n).mpr (E.le hz))

end ReciprocalSums.ComplexMultiplication.Analytic.Frame
