import DotsCMConductor

/-! CP336. Read the genuine pair in the dual order (H,L).
Contrary to the order of the N-cover table (L,H), the ordinary
cusp coordinate has first j(H) and second j(L). Both j's are taken
on the same PairClass; changing the scale cannot affect this order. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Velu UpperHalfPlane Filter Return Return.Landing
open AstraSelmer G5.AstraFrob DotsCurve.Good DotsCurve.TateImage WeierstrassCurve
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic

variable {A : Type} [CommRing A] {p N n q : ℕ} {f : Form p N}
    {o : Oriented A f} {e : A →+* ℤ_[2]}
    {π : A →+* ZMod N} {I : Ideal A} {H : AddSubgroup A} {u : U n}
    {y w v : A} {z : ℍ} {ιc : AA →+* ℂ}

def dualJ : PairClass → Fin 2 → ℂ := Quotient.lift
    (fun Q : Pair => ![(cusp Q.2)⁻¹,(cusp Q.1)⁻¹]) (by
  rintro P Q ⟨c,hc,h,h'⟩
  change ![(cusp P.2)⁻¹,(cusp P.1)⁻¹]= ![(cusp Q.2)⁻¹,(cusp Q.1)⁻¹]
  rw [←h,←h',cusp_scale _ hc,cusp_scale _ hc])

theorem dualJ_table (T : Tables ιc N) :
    dualJ T.point=ιc ∘ ![jr T.bot.μ,jr T.top.μ] := by
  change ![(cusp T.tgt.lattice.toAddSubgroup)⁻¹,(cusp T.src.lattice.toAddSubgroup)⁻¹] = _
  rw [←jr_cusp T.bot,←jr_cusp T.top,map_inv₀,map_inv₀,inv_inv,inv_inv]
  funext i;fin_cases i <;> rfl

theorem Shape.j (h : Shape o H z) : (cusp (H.map o.i.toAddMonoidHom))⁻¹=jj z := by
  obtain ⟨t,ht,ht'⟩ := h
  let C : Chart (H.map o.i.toAddMonoidHom) := ⟨t,z,ht,ht'⟩
  have he : C.pair.lattice.toAddSubgroup=H.map o.i.toAddMonoidHom :=
    AddSubgroup.ext (C.pair_mem)
  let W : Chart C.pair.lattice.toAddSubgroup :=
    ⟨t,z,ht,fun x => (C.pair_mem x).trans (ht' x)⟩
  rw [←he,Return.chart W,inv_div]
  rfl

theorem twins (hN : 1<N) {D : Fibre e o n}
    (hH : Runs (D.orbit I u) y w)
    (hL : Runs (D.orbit (I*RingHom.ker π) u) ((N:A)*y) w)
    (hw : o.i w≠0) (hz : o.i y=o.i w*(z:ℂ)) :
    Shape o (D.orbit I u) z ∧ dualJ (D.marked π I u)=bothJ hN z := by
  have hs := hH.shape hw hz
  have hs' : Shape o (D.orbit (I*RingHom.ker π) u) (otherZ hN z) := by
    apply hL.shape hw
    change o.i ((N:A)*y)=o.i w*((N:ℂ)*z)
    rw [map_mul,map_natCast,hz];ring
  refine ⟨hs,?_⟩
  change ![(cusp ((D.orbit I u).map o.i.toAddMonoidHom))⁻¹,
    (cusp ((D.orbit (I*RingHom.ker π) u).map o.i.toAddMonoidHom))⁻¹]=_
  rw [hs.j,hs'.j]
  rfl

def liftJ (ιc : AA →+* ℂ) (P : PairClass) : Fin 2 → AA :=
  Function.invFun ιc ∘ dualJ P

theorem liftJ_table (T : Tables ιc N) :
    liftJ ιc T.point= ![jr T.bot.μ,jr T.top.μ] := by
  funext i
  rw [liftJ,Function.comp_apply,dualJ_table]
  exact Function.leftInverse_invFun ιc.injective _

def AlgebraicAt (ιc : AA →+* ℂ) (P : PairClass) : Prop :=
  ιc ∘ liftJ ιc P=dualJ P

theorem algebraic_table (T : Tables ιc N) : AlgebraicAt ιc T.point := by
  rw [AlgebraicAt,liftJ_table,dualJ_table]

variable {m : ℚ} {b : ℕ → ℤ} {M : Model}
    {V : ℂ →+ Points (m:ℂ)} {c : ℂ} {P : PairClass}

def read (ιc : AA →+* ℂ) (M : Model) (m : ℚ) (P : PairClass) : Geom m :=
  toPoint (coords M (liftJ ιc P))

def plain (ιc : AA →+* ℂ) (m : ℚ) : Geom m →+ Points (m:ℂ) :=
  pointHom ιc (show ιc (ι ℚ m)=(m:ℂ) from map_ratCast ιc m)

theorem read_at {hN : 1<N} (hm : m≠0) (hl : m≠1)
    (h : Param M m hN b V c)
    (hp : AlgebraicAt ιc P) (hj : dualJ P=bothJ hN z)
    (hs : Landing.chart M N z 2≠0) :
    (leg (ι ℚ m)).Nonsingular (coords M (liftJ ιc P)) ∧
    plain ιc m (read ιc M m P)=V (c*QSeries.eichler m N b z) := by
  have hr : ιc ∘ coords M (liftJ ιc P)=coords M (bothJ hN z) := by
    rw [coords_map,show ιc ∘ liftJ ιc P=dualJ P from hp,hj]
  have hz : (leg (ι ℚ m)).Nonsingular (coords M (liftJ ιc P)) := by
    refine smooth_proj (delta_ne
      ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr hm)
      ((map_ne_one_iff (ι ℚ) (ι ℚ).injective).mpr hl)) ?_ ⟨2,?_⟩
    · rw [←Projective.map_equation _ (f:=ιc) ιc.injective,
        leg_map _ _ (show ιc (ι ℚ m)=(m:ℂ) from map_ratCast ιc m),hr]
      exact (h z).1
    intro h₀
    apply hs
    rw [chart_val M hN z,←hr,Function.comp_apply,h₀,map_zero]
  obtain ⟨h₁,h₂⟩ := project_map ιc (show ιc (ι ℚ m)=(m:ℂ) from map_ratCast ιc m) hz
  rw [hr] at h₁ h₂
  exact ⟨hz,h₂.symm.trans ((h z).2 h₁)⟩

open AstraQuadraticOrder
variable [NeZero N] [IsDedekindDomain A] [CharZero A] [Ring.HasFiniteQuotients A]
    [Fintype (ClassGroup A)] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem all_genuine (S : DyadicAt p π) (ho : p%8=7) (hd : 2∣N)
    (D : Fibre e o n) (R : Reps A N q) (ιc : AA →+* ℂ) (d : Disk A n) :
    AlgebraicAt ιc (D.genuine π R d) := by
  obtain ⟨T,hT,_⟩ := Velu.actual S ho hd D R ιc
  rw [←hT d]
  exact algebraic_table _

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.dualJ_table
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.twins
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.read_at
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.all_genuine
end