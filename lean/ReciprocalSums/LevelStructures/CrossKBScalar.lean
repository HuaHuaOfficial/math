import ReciprocalSums.GaloisActions.CrossGOddPrice
import ReciprocalSums.LevelStructures.CrossKAction
import ReciprocalSums.WeilPairing.Act
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad ι closureMap resGal over_base emb_zero Cuts)
open ReciprocalSums.EllipticCurves (Site atSite placeMap)
open ReciprocalSums.EllipticCurves.Tower Filter Finset
open ReciprocalSums.Frobenius (GI)
open scoped Classical Topology

/-! Coordinate lemma. The scalar relating two alternating symbols is
uniform on a whole finite torsion layer. No descent of the geometric
isomorphism to the global base field is used. -/
open ReciprocalSums.TateModule ReciprocalSums.Shear WeierstrassCurve OddBound
variable {K:Type} [Field K] [CharZero K] {α β m:K}

theorem axis_frame (ha : α≠0) (hb : β≠0) (hab : α≠β) :
    Frame (geomTor ha hb hab 1 (-1)) (geomTor ha hb hab (-1) 1) := by
  simp only [geomTor,tor1n,torn1]
  refine ⟨halve (emb_zero ha) (emb_zero hb) ((ι K).injective.ne hab),
    t0_double _ _ _,t1_double _ _ _,Affine.Point.some_ne_zero _,Affine.Point.some_ne_zero _,?_,?_⟩
  · intro h
    rw [T₀,Ta,Affine.Point.some.injEq] at h
    exact emb_zero ha h.1.symm
  intro P hP
  obtain ⟨u,v,rfl⟩ := torsion_surjective (emb_zero ha) (emb_zero hb) ((ι K).injective.ne hab) P hP
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp [t01]

variable (U:Axes (Geom α β))

def column (A:ReciprocalSums.TateModule.Tower (Geom α β)) (e:ℕ):Vect α β e:=
  ⟨A.point e,by
    change (2:ℕ)^e • A.point e=0
    rw [←Nat.cast_smul_eq_nsmul ℤ]
    simpa using kill A e⟩

theorem word (e:ℕ) (x:Vect α β e) :
    ∃a b:ℤ,a • column U.P e+b • column U.Q e=x:=by
  have hx:((2:ℤ)^e) • x.val=0:=by
    rw [show (2:ℤ)^e=↑((2:ℕ)^e) by simp,Nat.cast_smul_eq_nsmul]
    exact x.property
  obtain ⟨i,j,h⟩:=coordinates U e hx
  exact ⟨i,j,Subtype.ext h⟩

variable (hα:α≠0) (hm:β≠0) (hl:α≠β)
theorem symbol_primitive (e:ℕ) (u:ℤ)
    (hu:u • weil hα hm hl e (column U.P e) (column U.Q e)=0) :
    (u:ZMod (2^e))=0:=by
  let P:=column U.P e
  let Q:=column U.Q e
  have h₀:weil hα hm hl e P P=0:=congrArg Additive.ofMul (pairing_self hα hm hl e _)
  have h:u • P=0:=by
    apply weil_injective hα hm hl e
    rw [map_zsmul,map_zero]
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,b,rfl⟩:=word U e x
    change u • weil hα hm hl e P (a • P+b • Q)=0
    rw [map_add,map_zsmul,map_zsmul,h₀,smul_zero,zero_add,smul_comm u b,hu,smul_zero]
  have hk:combine U e u 0=0:=by
    rw [combine,zero_smul,add_zero]
    exact congrArg Subtype.val h
  have hd:=(kernel U e hk).1
  rw [← Int.cast_zero (R:=ZMod (2^e)),ZMod.intCast_eq_intCast_iff_dvd_sub]
  simpa using hd

theorem primitive_at (e:ℕ) :
    IsPrimitiveRoot (pairing hα hm hl e (column U.P e).val (column U.Q e).val) (2^e:ℕ) := by
  refine ⟨root hα hm hl (P:=(column U.P e).val) (Q:=(column U.Q e).val)
    (a:=e) (column U.P e).property (column U.Q e).property,?_⟩
  intro l h
  have hu : (l:ℤ) • weil hα hm hl e (column U.P e) (column U.Q e)=0 := by
    rw [natCast_zsmul]
    exact congrArg Additive.ofMul h
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using symbol_primitive U hα hm hl e l hu)

private theorem full_scalar {V W:Type} [AddCommGroup V] [AddCommGroup W] (x y:V)
    (hs:∀z:V,∃a b:ℤ,a • x+b • y=z)
    (A B:V→+W) (k:ℕ) (ha:k • A x=B x) (hb:k • A y=B y)
    (z:V) : k • A z=B z := by
  obtain ⟨a,b,rfl⟩:=hs z
  rw [map_add,map_zsmul,map_zsmul,nsmul_add,smul_comm k a,smul_comm k b,ha,hb,
    map_add,map_zsmul,map_zsmul]

def way (e:ℕ) (i:Geom α β ≃+ ReciprocalSums.Selmer.Geom m) :
    Vect α β e →+ ReciprocalSums.DescentCohomology.OddBound.Vect m e :=
  AddMonoidHom.mk' (fun x:Vect α β e=>⟨i x.val,by
    change (2:ℕ)^e • i x.val=0
    rw [←map_nsmul,show (2:ℕ)^e • x.val=0 from x.property,map_zero]⟩)
    (fun x y=>Subtype.ext (map_add i x.val y.val))

theorem uniform_scalar (h₀:m≠0) (h₁:m≠1) (e:ℕ) (i:Geom α β ≃+ ReciprocalSums.Selmer.Geom m) :
    ∃ k:ℕ,∀P Q:Geom α β,(2:ℕ)^e • P=0→(2:ℕ)^e • Q=0→
      pairing hα hm hl e P Q ^ k=ReciprocalSums.WeilPairing.pairing h₀ h₁ e (i P) (i Q) := by
  have h:=axis_frame hα hm hl
  obtain ⟨P,hP⟩:=construct h
  obtain ⟨Q,hQ⟩:=construct h.swap
  let B:Axes (Geom α β):=⟨P,Q,by rw [hP,hQ];exact h⟩
  let X:=column B.P e
  let Y:=column B.Q e
  let A:=weil hα hm hl e
  let D:=ReciprocalSums.DescentCohomology.OddBound.weil h₀ h₁ e
  let f:=way e i
  have hp:IsPrimitiveRoot ((A X Y).toMul:Ω K) ((2:ℕ)^e):=
    IsPrimitiveRoot.coe_units_iff.mpr (primitive_at B hα hm hl e)
  have hv:((D (f X) (f Y)).toMul:Ω K)^((2:ℕ)^e)=1:=
    congrArg Units.val (ReciprocalSums.WeilPairing.root h₀ h₁ (a:=e) (P:=(f X).val) (Q:=(f Y).val)
      (f X).property (f Y).property)
  obtain ⟨k,_,hk⟩:=hp.eq_pow_of_pow_eq_one hv
  have hxy:k • A X Y=D (f X) (f Y) :=
    congrArg Additive.ofMul (show (A X Y).toMul^k=(D (f X) (f Y)).toMul from Units.ext hk)
  have hyx:k • A Y X=D (f Y) (f X) := by
    have h₁' : A Y X= -A X Y := congrArg Additive.ofMul (pairing_flip hα hm hl e _ _)
    have h₂' : D (f Y) (f X)= -D (f X) (f Y) :=
      congrArg Additive.ofMul (ReciprocalSums.WeilPairing.pairing_flip h₀ h₁ e _ _)
    rw [h₁',h₂',←zero_sub,←zero_sub,nsmul_sub,nsmul_zero,hxy]
  have hxx (x:Vect α β e):k • A x x=D (f x) (f x) := by
    have h₁' : A x x=0 := congrArg Additive.ofMul (pairing_self hα hm hl e _)
    have h₂' : D (f x) (f x)=0 := congrArg Additive.ofMul (ReciprocalSums.WeilPairing.pairing_self h₀ h₁ e _)
    rw [h₁',h₂',nsmul_zero]
  have hX := full_scalar X Y (word B e) (A X) ((D (f X)).comp f) k (hxx X) hxy
  have hY := full_scalar X Y (word B e) (A Y) ((D (f Y)).comp f) k hyx (hxx Y)
  refine ⟨k,?_⟩
  intro x y hx hy
  let r:Vect α β e:=⟨x,hx⟩
  let t:Vect α β e:=⟨y,hy⟩
  exact congrArg Additive.toMul (full_scalar X Y (word B e) (A.flip t)
    ((D.flip (f t)).comp f) k (hX t) (hY t) r)


end ReciprocalSums.CrossPrime.Triad.Bank
end
