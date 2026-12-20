import ReciprocalSums.CMForms.CMResidue
import ReciprocalSums.Descent.ComplexMultiplication.CMTables

/-! The two projective q-planes of an actual marked old N-isogeny.
No assumption that the isogeny is fixed by inertia. The normalization
and its sign are detected from ONE point of the old 4N plane. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section

namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
open PeriodPair ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Selmer ReciprocalSums.Frobenius
open ReciprocalSums.EllipticCurves.CM.RealSlope ReciprocalSums.EllipticCurves.Good WeierstrassCurve
open scoped Classical

variable {L M : PeriodPair} {a b d e : ℂ} {ι : AA →+* ℂ}
  {N q : ℕ} (C : Cover L M (ZMod N))
  (A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b) (D : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι M d e)
  {k : Type} [Field k] {ρ : ZI →+* k} {g : GI}

theorem push_q [Fact q.Prime] (hn : ¬q∣N) :
    Function.Bijective (push (inc C) q) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro u v h
  have he : N • u=N • v := by rw [←(push_pull C u).1,←(push_pull C v).1,h]
  have hx : N • u.1=N • v.1 := congrArg Prod.fst he
  have hy : N • u.2=N • v.2 := congrArg Prod.snd he
  have hz : (N:ZMod q)≠0 := fun h => hn ((ZMod.natCast_eq_zero_iff N q).mp h)
  rw [nsmul_eq_mul,nsmul_eq_mul] at hx hy
  exact Prod.ext (mul_left_cancel₀ hz hx) (mul_left_cancel₀ hz hy)

private theorem gpair {m : AA} (h : g m=m) {P Q : Points m}
    (he : onPoints g.toRingHom (m:=m) (n:=m) h P=Q) :
    g (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).1=(ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair Q).1 ∧ g (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).2=(ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair Q).2 := by
  subst Q
  cases P with
  | zero => exact ⟨map_zero g,map_zero g⟩
  | some => exact ⟨rfl,rfl⟩

private theorem of_pair {m : AA} {P Q : Points m} (hp : P≠0) (hq : Q≠0)
    (hx : (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).1=(ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair Q).1)
    (hy : (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).2=(ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair Q).2) : P=Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some => rw [Affine.Point.some.injEq];exact ⟨hx,hy⟩

private theorem coordinates_ne {P : Points D.μ} (h : (2:ℕ) • P≠0) :
    P≠0 ∧ (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).1≠0 ∧ (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).2≠0 := by
  have hp : P≠0 := fun e => h (by rw [e,smul_zero])
  refine ⟨hp,?_⟩
  cases P with
  | zero => exact (hp rfl).elim
  | some x y hy =>
    have hn : y≠0 := by
      intro h'
      apply h
      rw [two_smul]
      exact Affine.Point.add_of_Y_eq rfl (by rw [neg_y,h',neg_zero])
    change x≠0 ∧ y≠0
    refine ⟨?_,hn⟩
    intro h'
    have he := (smooth D.nz D.no).mp hy
    rw [h',zero_mul,zero_mul] at he
    exact hn (sq_eq_zero_iff.mp he)

private theorem probe [NeZero N] :
    ∃ t : Plane (4*N), (2:ℕ) • D.entry (4*N) (push (inc C) (4*N) t)≠0 := by
  refine ⟨(1,0),?_⟩
  intro h
  have he := (D.independent (4*N)) (show
      D.entry (4*N) ((2:ℕ) • push (inc C) (4*N) (1,0))=D.entry (4*N) 0 by
    rw [map_nsmul,h,map_zero])
  have hw := congrArg (push (ret C) (4*N)) he
  rw [map_nsmul,(push_pull C _).1,map_zero,←mul_smul] at hw
  have hx : (2*N) • (1:ZMod (4*N))=0 := congrArg Prod.fst hw
  rw [nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at hx
  have hn := NeZero.pos N
  have hc := Nat.le_of_dvd (by omega : 0<2*N) hx
  omega

variable [NeZero N]

def kernelX (P : Points A.μ) : AA :=
  ∑ j : ZMod N,(ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (P+A.entry N (ray C j))).1

def kernelY (P : Points A.μ) : AA :=
  ∑ j : ZMod N,(ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (P+A.entry N (ray C j))).2

def Measured (r : AA) (o : Plane (2*N)) : Prop :=
  ∀ n : ℕ, ∀ [NeZero n], ∀ t : Plane n,
    let P := D.entry n (push (inc C) n t)
    P≠0 → r^2 * (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).1=kernelX C A (A.entry n t)-kernelX C A (A.entry (2*N) o)
       ∧ r^3 * (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).2=kernelY C A (A.entry n t)

private theorem old_entry {m : ℕ} [NeZero m] (hA : OldAt ρ q A.μ)
    (hg : Inertia ρ g) (ha : g A.μ=A.μ) (hm : ¬q∣m) (x : Plane m) :
    onPoints g.toRingHom (m:=A.μ) (n:=A.μ) ha (A.entry m x)=A.entry m x :=
  (hA.2 g hg).choose_spec m hm _ (A.torsion x)

private theorem kernel_move (hn : ¬q∣N) (hA : OldAt ρ q A.μ)
    (hg : Inertia ρ g) (ha : g A.μ=A.μ) {P Q : Points A.μ}
    (he : onPoints g.toRingHom (m:=A.μ) (n:=A.μ) ha P=Q) :
    g (kernelX C A P)=kernelX C A Q ∧ g (kernelY C A P)=kernelY C A Q := by
  have move (j : ZMod N) : onPoints g.toRingHom (m:=A.μ) (n:=A.μ) ha
      (P+A.entry N (ray C j)) = Q+A.entry N (ray C j) := by
    exact (onPoints_add g.toRingHom (m:=A.μ) (n:=A.μ) ha P (A.entry N (ray C j))).trans
      (congrArg₂ (fun x y : Points A.μ => x+y) he (old_entry A hA hg ha hn (ray C j)))
  unfold kernelX kernelY
  rw [map_sum,map_sum]
  exact ⟨Finset.sum_congr rfl (fun j _ => (gpair ha (move j)).1),
    Finset.sum_congr rfl (fun j _ => (gpair ha (move j)).2)⟩

variable [Fact q.Prime]

/-- The same period sign, not a different choice after Galois transport. -/
theorem signed_scale (hq : 2<q) (hn : ¬q∣N)
    (hA : OldAt ρ q A.μ) (hD : OldAt ρ q D.μ) :
    ∃ (r : AA) (o : Plane (2*N)), r≠0 ∧ ι r=D.D.r/A.D.r ∧
      Measured C A D r o ∧ ∀ g : GI, Inertia ρ g →
        g r=r ∧ g (kernelX C A (A.entry (2*N) o))=kernelX C A (A.entry (2*N) o) := by
  obtain ⟨r,o,hr,hι,h⟩ := planes C A D
  have hm : Measured C A D r o := fun n _ t => (h n t).2
  refine ⟨r,o,hr,hι,hm,?_⟩
  intro g hg
  have ha : g A.μ=A.μ := (hA.2 g hg).choose
  have hd : g D.μ=D.μ := (hD.2 g hg).choose
  have h2 : ¬q∣2 := fun h => hq.not_ge (Nat.le_of_dvd (by decide) h)
  have h₂ : ¬q∣2*N := fun h => ((Fact.out : q.Prime).dvd_mul.mp h).elim h2 hn
  have h₄ : ¬q∣4*N := by
    rw [show 4*N=2*(2*N) by ring]
    exact fun h => ((Fact.out : q.Prime).dvd_mul.mp h).elim h2 h₂
  have ho := (kernel_move C A hn hA hg ha (old_entry A hA hg ha h₂ o)).1
  refine ⟨?_,ho⟩
  obtain ⟨t,ht⟩ := probe C D
  obtain ⟨hp,hx,hy⟩ := coordinates_ne D ht
  obtain ⟨hu,hv⟩ := kernel_move C A hn hA hg ha (old_entry A hA hg ha h₄ t)
  obtain ⟨hx',hy'⟩ := gpair hd (old_entry D hD hg hd h₄ (push (inc C) (4*N) t))
  obtain ⟨ex,ey⟩ := hm (4*N) t hp
  have hs := congrArg g ex
  have hc := congrArg g ey
  rw [map_mul,map_pow,hx',map_sub,hu,ho,←ex] at hs
  rw [map_mul,map_pow,hy',hv,←ey] at hc
  have hsq := mul_right_cancel₀ hx hs
  have hcu := mul_right_cancel₀ hy hc
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  rw [←pow_succ,←hsq,←pow_succ]
  exact hcu

theorem paired_q (hq : 2<q) (hn : ¬q∣N)
    (hA : OldAt ρ q A.μ) (hD : OldAt ρ q D.μ)
    (hg : Inertia ρ g) (ha : g A.μ=A.μ) (hd : g D.μ=D.μ)
    (t u : Plane q) (he : onPoints g.toRingHom (m:=A.μ) (n:=A.μ) ha
      (A.entry q t)=A.entry q u) :
    onPoints g.toRingHom (m:=D.μ) (n:=D.μ) hd
      (D.entry q (push (inc C) q t))=D.entry q (push (inc C) q u) := by
  by_cases ht : t=0
  · have hz : u=0 := A.independent q (by rw [←he,ht];simp only [map_zero];rfl)
    simp only [ht,hz,map_zero]
    rfl
  have hu : u≠0 := by
    intro h
    apply ht
    apply A.independent q
    apply onPoints_injective g.toRingHom (m:=A.μ) (n:=A.μ) ha
    rw [he,h]
    simp only [map_zero]
    rfl
  have non {w : Plane q} (hw : w≠0) : D.entry q (push (inc C) q w)≠0 := by
    intro h
    apply hw
    apply (push_q C hn).1
    apply D.independent q
    simp only [h,map_zero]
  have hn' : onPoints g.toRingHom (m:=D.μ) (n:=D.μ) hd
      (D.entry q (push (inc C) q t))≠0 := by
    intro h
    exact non ht (onPoints_injective g.toRingHom hd (h.trans (onPoints_zero g.toRingHom (m:=D.μ) (n:=D.μ) hd).symm))
  obtain ⟨r,o,hr,_,hm,hfix⟩ := signed_scale C A D hq hn hA hD
  obtain ⟨hrg,hog⟩ := hfix g hg
  obtain ⟨hx,hy⟩ := hm q t (non ht)
  obtain ⟨hx',hy'⟩ := hm q u (non hu)
  obtain ⟨hs,hy₀⟩ := kernel_move C A hn hA hg ha he
  obtain ⟨h₁,h₂⟩ := gpair hd (P:=D.entry q (push (inc C) q t)) rfl
  have e₁ := congrArg g hx
  have e₂ := congrArg g hy
  rw [map_mul,map_pow,hrg,h₁,map_sub,hs,hog,←hx'] at e₁
  rw [map_mul,map_pow,hrg,h₂,hy₀,←hy'] at e₂
  exact of_pair hn' (non hu) (mul_left_cancel₀ (pow_ne_zero 2 hr) e₁)
    (mul_left_cancel₀ (pow_ne_zero 3 hr) e₂)

def qray (C : Cover L M (ZMod N)) (l : Option (ZMod q)) : Plane q :=
  push (inc C) q (ReciprocalSums.ComplexMultiplication.Analytic.ray q l 1)

omit [NeZero N] in
private theorem qray_ne (hn : ¬q∣N) (l : Option (ZMod q)) : qray C l ≠ 0 := by
  intro h
  have he := (push_q C hn).1 (h.trans (map_zero (push (inc C) q)).symm)
  cases l with
  | none => exact one_ne_zero (congrArg Prod.fst he)
  | some => exact one_ne_zero (congrArg Prod.snd he)

omit [NeZero N] in
theorem paired_directions (hn : ¬q∣N) :
    Function.Bijective (fun l : Option (ZMod q) => direction (qray C l)) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro l m h
  obtain ⟨u,hu⟩ := common (qray_ne C hn l) (qray_ne C hn m) h
  unfold qray at hu
  rw [←map_nsmul] at hu
  have he := congrArg direction ((push_q C hn).1 hu)
  have left : direction (ReciprocalSums.ComplexMultiplication.Analytic.ray q l 1)=l := by
    cases l <;> simp [direction,ReciprocalSums.ComplexMultiplication.Analytic.ray]
  have right : direction ((u:ZMod q).val • ReciprocalSums.ComplexMultiplication.Analytic.ray q m 1)=m := by
    cases m <;> simp [direction,ReciprocalSums.ComplexMultiplication.Analytic.ray,nsmul_eq_mul]
  exact left.symm.trans (he.trans right)

theorem paired_axes (hq : 2<q) (hn : ¬q∣N)
    (hA : OldAt ρ q A.μ) (hD : OldAt ρ q D.μ)
    (hg : Inertia ρ g) (ha : g A.μ=A.μ) (hd : g D.μ=D.μ)
    (l m : Option (ZMod q)) (u : (ZMod q)ˣ)
    (he : onPoints g.toRingHom (m:=A.μ) (n:=A.μ) ha (A.axis l 1)=A.axis m (u:ZMod q)) :
    ∃ v : (ZMod q)ˣ, onPoints g.toRingHom (m:=D.μ) (n:=D.μ) hd
      (D.axis (direction (qray C l)) 1)=D.axis (direction (qray C m)) (v:ZMod q) := by
  have relation := paired_q C A D hq hn hA hD hg ha hd
      (ReciprocalSums.ComplexMultiplication.Analytic.ray q l 1) (ReciprocalSums.ComplexMultiplication.Analytic.ray q m (u:ZMod q)) he
  obtain ⟨s,hs⟩ := direction_scale (qray_ne C hn l)
  obtain ⟨t,ht⟩ := direction_scale (qray_ne C hn m)
  let U := D.axis (direction (qray C l))
  let V := D.axis (direction (qray C m))
  let G := pointHom g.toRingHom (m:=D.μ) (n:=D.μ) hd
  have hl : D.entry q (qray C l)=U (s:ZMod q) := by
    refine (congrArg (D.entry q) hs).trans ?_
    rw [map_nsmul]
    change (s:ZMod q).val • U 1=_
    rw [←map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  have hm : D.entry q (qray C m)=V (t:ZMod q) := by
    refine (congrArg (D.entry q) ht).trans ?_
    rw [map_nsmul]
    change (t:ZMod q).val • V 1=_
    rw [←map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  have h' : G (U (s:ZMod q)) = V ((u:ZMod q)*(t:ZMod q)) := by
    have h₁ : (u:ZMod q).val • (1:ZMod q)=(u:ZMod q) := by
      rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    conv_rhs at relation => rw [←h₁,map_nsmul,map_nsmul,map_nsmul]
    change G (D.entry q (qray C l))=(u:ZMod q).val • D.entry q (qray C m) at relation
    rw [hl,hm,←map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val] at relation
    exact relation
  refine ⟨s⁻¹*(u*t),?_⟩
  have lift := congrArg (fun P : Points D.μ => (↑s⁻¹:ZMod q).val • P) h'
  change G (U 1)=V ((↑s⁻¹:ZMod q)*((u:ZMod q)*(t:ZMod q)))
  rw [←map_nsmul,←map_nsmul,←map_nsmul V] at lift
  simpa only [nsmul_eq_mul,ZMod.natCast_zmod_val,Units.inv_mul] using lift

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
