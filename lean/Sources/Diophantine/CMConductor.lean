import DotsCMAssembly
import DotsCMDelete
import DotsModelFinite

/-! CP335. For the true CM lattices the multiplier test is exactly
divisibility by 2^(n+2). Thus every fixed finite list of SL₂ orbits
is missed on *every* sufficiently high layer, uniformly in the ideal,
its representative, the split data and the Dyadic character. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate PeriodPair Velu UpperHalfPlane Matrix Filter Return.Landing
open scoped Classical nonZeroDivisors MatrixGroups
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N n q : ℕ} {f : Form p N}
    {o : Oriented A f} {e : A →+* ℤ_[2]}
    {I : Ideal A} {H : AddSubgroup A} {u : U n} {y w : A} {z : ℍ}

def Shape (o : Oriented A f) (H : AddSubgroup A) (z : ℍ) : Prop :=
  ∃ t : ℂ, t≠0 ∧ ∀x:ℂ, x∈H.map o.i.toAddMonoidHom ↔
    ∃ i j : ℤ, x=t*(i*(z:ℂ)+j)

theorem Runs.shape (h : Runs H y w) (hw : o.i w≠0) (hz : o.i y = o.i w*(z:ℂ)) :
    Shape o H z := by
  refine ⟨o.i w,hw,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨i,j,rfl⟩ := (h t).mp ht
    refine ⟨i,j,?_⟩
    change o.i _ = _
    rw [map_add,map_mul,map_mul,map_intCast,map_intCast,hz];ring
  rintro ⟨i,j,rfl⟩
  refine ⟨(i:A)*y+(j:A)*w,(h _).mpr ⟨i,j,rfl⟩,?_⟩
  change o.i _ = _
  rw [map_add,map_mul,map_mul,map_intCast,map_intCast,hz];ring

theorem Shape.translate (h : Shape o H z) (γ : SL(2,ℤ)) : Shape o H (γ•z) := by
  obtain ⟨w,hw,h⟩ := h
  let a := γ 0 0
  let b := γ 0 1
  let c := γ 1 0
  let d := γ 1 1
  let θ := (c:ℂ)*z+d
  have he : ((γ•z:ℍ):ℂ)=((a:ℂ)*z+b)/θ := by
    rw [coe_specialLinearGroup_apply γ z]
    simp [a,b,c,d,θ]
  have hn : θ≠0 := by
    intro hh
    rw [hh,div_zero] at he
    exact (γ•z:ℍ).ne_zero he
  have had : a*d-b*c=1 := by
    have hm := γ.property
    rw [Matrix.det_fin_two] at hm
    exact hm
  have had' : (a:ℂ)*d-(b:ℂ)*c=1 := by exact_mod_cast had
  have hu (i j : ℤ) :
      w*θ*(i*((γ•z:ℍ):ℂ)+j)=w*(((i*a+j*c:ℤ):ℂ)*z+((i*b+j*d:ℤ):ℂ)) := by
    rw [he]
    push_cast
    field_simp
    unfold θ
    ring
  refine ⟨w*θ,mul_ne_zero hw hn,fun x => ?_⟩
  rw [h]
  constructor
  · rintro ⟨i,j,rfl⟩
    refine ⟨i*d-j*c,j*a-i*b,?_⟩
    rw [hu]
    push_cast
    linear_combination -w*((i:ℂ)*z+j)*had'
  · rintro ⟨i,j,rfl⟩
    exact ⟨i*a+j*c,i*b+j*d,hu i j⟩

def Stabilizes (o : Oriented A f) (z : ℍ) (r : ℕ) : Prop :=
  ∀ (x:A) (i j:ℤ), ∃ u v:ℤ,
    (r:ℂ)*o.i x*(i*(z:ℂ)+j)=u*(z:ℂ)+v

theorem Shape.stabilizes (h : Shape o H z) (r : ℕ) :
    Stabilizes o z r ↔ ∀x:A, ∀t∈H, (r:A)*x*t∈H := by
  obtain ⟨w,hw,h⟩ := h
  constructor
  · intro hs x t ht
    obtain ⟨i,j,hij⟩ := (h (o.i t)).mp ⟨t,ht,rfl⟩
    obtain ⟨a,b,hab⟩ := hs x i j
    have hx : o.i ((r:A)*x*t)∈H.map o.i.toAddMonoidHom := by
      refine (h _).mpr ⟨a,b,?_⟩
      rw [map_mul,map_mul,map_natCast,hij,←hab]
      ring
    obtain ⟨y,hy,he⟩ := hx
    exact o.inj he ▸ hy
  intro hs x i j
  obtain ⟨t,ht,he⟩ := (h _).mpr ⟨i,j,rfl⟩
  change o.i t=w*(i*(z:ℂ)+j) at he
  obtain ⟨a,b,hab⟩ := (h (o.i ((r:A)*x*t))).mp ⟨_,hs x t ht,rfl⟩
  rw [map_mul,map_mul,map_natCast,he] at hab
  exact ⟨a,b,mul_left_cancel₀ hw (by rw [←hab];ring)⟩

theorem conductor {D : Fibre e o n} (hi : Clean I 2)
    (hz : Shape o (D.orbit I u) z) (r : ℕ) :
    Stabilizes o z r ↔ 2^(n+2) ∣ r := by
  rw [hz.stabilizes]
  constructor
  · intro h
    obtain ⟨x,hl,hr⟩ := D.onto 1 0
    obtain ⟨t,ht,hl',hr'⟩ := D.axis hi u
    have hc := ((D.mem_left _ _).mp (h x t ht)).2
    simp only [map_mul,map_natCast,hl,hr,hl',hr',mul_one,mul_zero] at hc
    exact (CharP.cast_eq_zero_iff _ _ _).mp
      (u.isUnit.mul_left_inj.mp (by rw [hc,zero_mul]))
  · rintro ⟨k,rfl⟩ x t ht
    rw [Nat.cast_mul,mul_assoc,mul_assoc]
    exact D.conductor_mem (I.mul_mem_left _ (I.mul_mem_left _ ((D.mem_left _ _).mp ht).1)) _

theorem avoids (o : Oriented A f) (B : Finset ℍ) :
    ∃ b : ℕ, ∀ {n : ℕ}, b≤n → ∀ {e : A →+* ℤ_[2]} {D : Fibre e o n}
      {I : Ideal A} {u : U n} {z : ℍ}, Clean I 2 → Shape o (D.orbit I u) z →
        ∀γ:SL(2,ℤ), γ•z∉B := by
  let a (z:ℍ) := sInf {r:ℕ | 0<r ∧ Stabilizes o z r}
  refine ⟨B.sup a,?_⟩
  intro n hn e D I u z hi hz γ hγ
  have hc := conductor (D:=D) hi (hz.translate γ)
  have he : Set.Nonempty {r:ℕ | 0<r ∧ Stabilizes o (γ•z) r} :=
    ⟨2^(n+2),by positivity,(hc _).mpr dvd_rfl⟩
  have ha : 0<a (γ•z) ∧ Stabilizes o (γ•z) (a (γ•z)) := Nat.sInf_mem he
  have h₀ : 2^(n+2) ≤ n :=
    (Nat.le_of_dvd ha.1 ((hc _).mp ha.2)).trans ((Finset.le_sup hγ).trans hn)
  have h₁ := (n+2).lt_two_pow_self
  omega

theorem chart_safe (o : Oriented A f) (M : Model) (hN : 1<N)
    (he : ∀ᶠ z:ℍ in atImInfty, chart M N z 2≠0) :
    ∃ b : ℕ, ∀ {n : ℕ}, b≤n → ∀ {e : A →+* ℤ_[2]} {D : Fibre e o n}
      {I : Ideal A} {u : U n} {z : ℍ}, Clean I 2 → Shape o (D.orbit I u) z →
        chart M N z 2≠0 := by
  obtain ⟨B,hB⟩ := chart_finite M hN he
  obtain ⟨b,hb⟩ := avoids o B
  refine ⟨b,?_⟩
  intro n hn e D I u z hi hz h₀
  obtain ⟨γ,hγ⟩ := hB z h₀
  exact hb hn hi hz γ hγ

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Runs.shape
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Shape.translate
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Shape.stabilizes
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.conductor
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.avoids
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.chart_safe
end