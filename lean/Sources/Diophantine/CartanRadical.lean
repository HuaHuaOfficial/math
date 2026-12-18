import ReceiverCM
import Mathlib.Algebra.QuadraticAlgebra.Basic
import AstraInertiaFlip

/-! CP273a. The residue map of the same oriented CM order and
the nonsplit torus on all genuine index-q neighbours, including
old proper suborders. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Cartan
open scoped Classical
open QuadraticAlgebra
variable {A : Type} [CommRing A] {p q N : ℕ} {f : Form p N} {I : AddSubgroup A}

abbrev Res (f : Form p N) (q : ℕ) :=
  QuadraticAlgebra (ZMod q) (-(N*f.c:ZMod q)) (-(f.b:ZMod q))

abbrev NoRoot (f : Form p N) (q : ℕ) :=
  Fact (∀ r : ZMod q, r ^ 2 ≠ -(N*f.c:ZMod q) + (-(f.b:ZMod q))*r)

theorem noRoot (f : Form p N) (hin : ¬ IsSquare (-(p:ZMod q))) :
    NoRoot f q := by
  have he : (f.b : ZMod q)^2+p=4*N*f.c := by
    simpa using congrArg (Nat.castRingHom (ZMod q)) f.discr
  refine ⟨fun r hr => hin ⟨2*r+f.b,?_⟩⟩
  linear_combination -4*hr - he

structure OrderMap (A : Type) [CommRing A] (f : Form p N) (q : ℕ) where
  red : A →+* Res f q
  onto : Function.Surjective red
  divides : ∀ x, red x=0 → (q:A) ∣ x

variable [Fact q.Prime]

theorem residual (o : Oriented A f) :
    ∃ e : OrderMap A f q, e.red o.root = omega := by
  have hw : (omega : Res f q)^2+(f.b : Res f q)*omega+(N : Res f q)*(f.c : Res f q) = 0 := by
    rw [sq,omega_mul_omega_eq_algebraMap]
    simp only [map_neg,map_mul,map_natCast]
    ring
  obtain ⟨g,hg⟩ := o.eval _ _ hw
  have hc (a b : ℤ) :
      g (a+b*o.root) = (⟨a,b⟩ : Res f q) := by
    rw [map_add,map_mul,map_intCast,map_intCast,hg]
    rw [mk_eq_add_smul_omega,Algebra.smul_def,map_intCast,map_intCast]
  refine ⟨⟨g,?_,?_⟩, hg⟩
  · rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
    exact ⟨_,hc a b⟩
  · intro x hx
    obtain ⟨a,b,rfl⟩ := o.coords x
    rw [hc] at hx
    have aux (i : ℤ) (hi : (i:ZMod q)=0) : (q:A) ∣ i := by
      have hv := (CharP.intCast_eq_zero_iff (ZMod q) q i).mp hi
      simpa using map_dvd (Int.castRingHom A) hv
    exact dvd_add (aux a (congrArg re hx)) (dvd_mul_of_dvd_left (aux b (congrArg im hx)) _)

/-- The literal type used in ReceiverLines, extended to old
lattices of arbitrary conductor prime to q. -/
abbrev Index (M : AddSubgroup A) (q : ℕ) :=
  {H : AddSubgroup M // Nonempty ((M ⧸ H) ≃+ ZMod q)}

example (J : Ideal A) : Index J.toAddSubgroup q = Split.Neighbour J q := rfl

namespace OrderMap
variable (e : OrderMap A f q)

theorem red_cast : e.red (q:A) = 0 := by
  rw [map_natCast,← map_natCast (algebraMap (ZMod q) (Res f q)),ZMod.natCast_self,map_zero]

structure Fresh (M : AddSubgroup A) : Prop where
  lifts : ∀ z : Res f q, ∃ x : M, e.red x=z
  ker : ∀ x : M, e.red x=0 → ∃ y : M, q • y=x

theorem ideal {J : Ideal A} (h : Clean J q) : e.Fresh J.toAddSubgroup := by
  constructor
  · intro z
    obtain ⟨i,hi,y,hy,hiy⟩ := h.exists
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hy
    have he : e.red i=1 := by simpa [e.red_cast] using congrArg e.red hiy
    obtain ⟨a,rfl⟩ := e.onto z
    exact ⟨⟨a*i, J.mul_mem_left _ hi⟩,by change e.red (a*i)=_; rw [map_mul,he,mul_one]⟩
  intro x hx
  have he : (x:A) ∈ Ideal.span {(q:A)} * J := by
    rw [Ideal.mul_eq_inf_of_isCoprime h.symm]
    exact ⟨Ideal.mem_span_singleton.mpr (e.divides _ hx),x.property⟩
  obtain ⟨z,hz,hz'⟩ := Ideal.mem_span_singleton_mul.mp he
  exact ⟨⟨z,hz⟩,Subtype.ext (by simpa [nsmul_eq_mul] using hz')⟩

def form (I : AddSubgroup A) (u : Res f q) : I →+ ZMod q where
  toFun x := (u*e.red x).im
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

theorem hits (h : e.Fresh I) (u : (Res f q)ˣ) :
    Function.Surjective (e.form I u) := by
  intro z
  obtain ⟨x,hx⟩ := h.lifts ((↑u⁻¹:Res f q) * (⟨0,z⟩ : Res f q))
  refine ⟨x,?_⟩
  change ((u:Res f q) * e.red x).im=z
  rw [hx,←mul_assoc,Units.mul_inv,one_mul]

def axis (h : e.Fresh I) (u : (Res f q)ˣ) : Index I q :=
  ⟨(e.form I u).ker,⟨QuotientAddGroup.quotientKerEquivOfSurjective _ (e.hits h u)⟩⟩

variable [NoRoot f q]

theorem dual (h : e.Fresh I) (g : I →+ ZMod q) (hg : Function.Surjective g) :
    ∃ u : (Res f q)ˣ, e.form I u = g := by
  obtain ⟨i,hi⟩ := h.lifts 1
  obtain ⟨j,hj⟩ := h.lifts omega
  let a := g i
  let b := g j
  let w : Res f q := ⟨b+f.b*a,a⟩
  have hw (x : I) : g x = (w*e.red x).im := by
    let r := e.red x
    let y := x - r.re.val • i - r.im.val • j
    have hy : e.red y=0 := by
      change e.red ((x : A)-r.re.val • (i:A)-r.im.val • (j:A))=0
      rw [map_sub,map_sub,map_nsmul,map_nsmul,hi,hj]
      change r-r.re.val • (1:Res f q)-r.im.val • omega=0
      rw [sub_sub,← Nat.cast_smul_eq_nsmul (ZMod q),
        ← Nat.cast_smul_eq_nsmul (ZMod q) (r.im.val),
        ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,re_smul_add_im_smul,sub_self]
    obtain ⟨z,hz⟩ := h.ker y hy
    have hb := congrArg g hz
    simp [y,map_nsmul,nsmul_eq_mul] at hb
    change g x = (w*r).im
    simp only [w,im_mul,a,b]
    linear_combination -hb
  have hn : w ≠ 0 := by
    intro hz
    obtain ⟨x,hx⟩ := hg 1
    simpa [hz,hx] using hw x
  exact ⟨Units.mk0 w hn,AddMonoidHom.ext fun x => (hw x).symm⟩

theorem onto_axis (h : e.Fresh I) : Function.Surjective (e.axis h) := by
  rintro ⟨H,⟨u⟩⟩
  let g := u.toAddMonoidHom.comp (QuotientAddGroup.mk' H)
  obtain ⟨w,hw⟩ := e.dual h g (u.surjective.comp (QuotientAddGroup.mk'_surjective H))
  refine ⟨w,Subtype.ext ?_⟩
  change (e.form I w).ker = H
  rw [hw]
  ext x
  simp [g]

end OrderMap

def scalar (f : Form p N) (q : ℕ) : (ZMod q)ˣ →* (Res f q)ˣ :=
  Units.map (algebraMap (ZMod q) (Res f q)).toMonoidHom

abbrev Torus (f : Form p N) (q : ℕ) :=
  (Res f q)ˣ ⧸ (scalar f q).range

def image (f : Form p N) (q : ℕ) : (Res f q)ˣ →* Torus f q :=
  QuotientGroup.mk' _

theorem scalar_injective (f : Form p N) (q : ℕ) :
    Function.Injective (scalar f q) := by
  intro x y h
  have he := congrArg (fun z : (Res f q)ˣ => (z.val).re) h
  exact Units.ext he

theorem rational_iff (u : (Res f q)ˣ) :
    u ∈ (scalar f q).range ↔ (u:Res f q).im=0 := by
  constructor
  · rintro ⟨c,rfl⟩
    rfl
  · intro hu
    have hr : (u:Res f q).re ≠ 0 := by
      intro hr
      exact u.ne_zero (QuadraticAlgebra.ext hr hu)
    exact ⟨Units.mk0 _ hr, Units.ext (QuadraticAlgebra.ext rfl hu.symm)⟩

namespace OrderMap
variable (e : OrderMap A f q)

theorem isotropy (h : e.Fresh I) (u v : (Res f q)ˣ) :
    e.axis h u = e.axis h v ↔ image f q u = image f q v := by
  change _ ↔ (u : Torus f q) = (v : Torus f q)
  rw [QuotientGroup.eq,rational_iff]
  constructor
  · intro he
    obtain ⟨x,hx⟩ := h.lifts (↑u⁻¹)
    have hm : x ∈ (e.axis h u).val := by
      change ((u:Res f q)*e.red x).im=0
      rw [hx,Units.mul_inv,im_one]
    rw [he] at hm
    change ((v:Res f q)*e.red x).im=0 at hm
    rw [hx,mul_comm (v:Res f q)] at hm
    exact hm
  · intro hu
    obtain ⟨c,hc⟩ := (rational_iff (u⁻¹*v)).mpr hu
    have hv : v=scalar f q c*u := by rw [hc,mul_comm (u⁻¹*v) u,mul_inv_cancel_left]
    rw [hv]
    refine Subtype.ext (AddSubgroup.ext fun x => ?_)
    change ((u:Res f q)*e.red x).im=0 ↔
      (algebraMap (ZMod q) (Res f q) (c:ZMod q)*(u:Res f q)*e.red x).im=0
    rw [mul_assoc,←Algebra.smul_def,im_smul,smul_eq_mul,mul_eq_zero]
    exact (or_iff_right c.ne_zero).symm

variable [NoRoot f q]

def orbit (h : e.Fresh I) : Torus f q ≃ Index I q :=
  Equiv.ofBijective (fun t => e.axis h (Quotient.out t)) (by
    constructor
    · intro x y he
      have w := (e.isotropy h _ _).mp he
      exact (Quotient.out_eq x).symm.trans (w.trans (Quotient.out_eq y))
    · intro v
      obtain ⟨u,rfl⟩ := e.onto_axis h v
      exact ⟨image f q u,(e.isotropy h _ _).mpr (Quotient.out_eq _)⟩)

theorem orbit_image (h : e.Fresh I) (u : (Res f q)ˣ) :
    e.orbit h (image f q u)=e.axis h u :=
  (e.isotropy h _ _).mpr (Quotient.out_eq _)

end OrderMap

theorem card_field : Nat.card (Res f q)=q*q := by
  rw [Nat.card_congr (equivProd _ _),Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card]

variable [NoRoot f q]

theorem card : Nat.card (Torus f q)=q+1 := by
  have hq := (Fact.out (p:=q.Prime)).one_lt
  have hs : Nat.card (scalar f q).range = Nat.card (ZMod q)ˣ :=
    (Nat.card_congr (Equiv.ofInjective _ (scalar_injective f q))).symm
  have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (scalar f q).range
  rw [hs,Nat.card_units,Nat.card_units,card_field,
    show Nat.card (ZMod q)=q by rw [Nat.card_eq_fintype_card,ZMod.card]] at he
  change q*q-1 = Nat.card (Torus f q)*(q-1) at he
  apply Nat.mul_right_cancel (show 0 < q-1 by omega)
  rw [← he]
  rw [Nat.mul_sub,mul_one]
  have hh : (q+1)*q=q*q+q := by ring
  omega

theorem generator :
    ∃ g : Torus f q, ∀ t, t ∈ Subgroup.zpowers g := by
  let _ : Finite (Res f q) := Finite.of_equiv _ (equivProd _ _).symm
  exact IsCyclic.exists_generator

theorem period {g : Torus f q} (hg : ∀ t, t ∈ Subgroup.zpowers g) :
    g^(q+1)=1 := by
  rw [←card (f:=f),←orderOf_eq_card_of_forall_mem_zpowers hg]
  exact pow_orderOf_eq_one _

theorem full_sum (e : OrderMap A f q) (h : e.Fresh I) {g : Torus f q}
    (hg : ∀ t, t ∈ Subgroup.zpowers g) {M : Type*} [AddCommMonoid M]
    [Fintype (Index I q)] (Z : Index I q → M) :
    ∑ j ∈ Finset.range (q+1), Z (e.orbit h (g^j)) = ∑ v, Z v := by
  let _ : Fintype (Torus f q) := Fintype.ofEquiv _ (e.orbit h).symm
  rw [← Equiv.sum_comp (e.orbit h) Z]
  have hun := IsCyclic.image_range_card hg
  rw [card] at hun
  have hi : Set.InjOn (fun j : ℕ => g^j) (Finset.range (q+1)) := by
    apply Finset.card_image_iff.mp
    rw [hun,Finset.card_univ,Finset.card_range,←Nat.card_eq_fintype_card,card]
  rw [←hun,Finset.sum_image hi]

end DotsCurve.Center.Receiver.CM.Cartan
#print axioms DotsCurve.Center.Receiver.CM.Cartan.noRoot
#print axioms DotsCurve.Center.Receiver.CM.Cartan.residual
#print axioms DotsCurve.Center.Receiver.CM.Cartan.OrderMap.ideal
#print axioms DotsCurve.Center.Receiver.CM.Cartan.OrderMap.orbit
#print axioms DotsCurve.Center.Receiver.CM.Cartan.card
#print axioms DotsCurve.Center.Receiver.CM.Cartan.generator
#print axioms DotsCurve.Center.Receiver.CM.Cartan.full_sum


/-! CP274. Clean reduction survives old conductors, and each
actual inert neighbour has precisely the new multiplier order.
The same line acts on both lattices in the level pair. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Cartan
open scoped Classical
open QuadraticAlgebra
variable {A : Type} [CommRing A] {p q N : ℕ} {f : Form p N} {I : AddSubgroup A}

variable [Fact q.Prime]

namespace OrderMap
variable {e : OrderMap A f q}

theorem Fresh.restrict (h : e.Fresh I) {n : ℕ} {H : AddSubgroup A}
    (hk : H ≤ I) (hm : ∀ x ∈ I, n • x ∈ H) (hn : q.Coprime n) :
    e.Fresh H := by
  obtain ⟨a,b,hab⟩ := hn.isCoprime
  have eq (x : A) : a • (q • x) + b • (n • x)=x := by
    simpa only [add_smul,mul_smul,one_smul,natCast_zsmul] using
      congrArg (fun t : ℤ => t • x) hab
  constructor
  · intro z
    obtain ⟨x,rfl⟩ := h.lifts z
    refine ⟨⟨b • (n • (x:A)),H.zsmul_mem (hm _ x.property) b⟩,?_⟩
    have he := congrArg e.red (eq x)
    rw [map_add,map_zsmul,map_nsmul,nsmul_eq_mul,
      ←map_natCast (algebraMap (ZMod q) (Res f q)),ZMod.natCast_self,map_zero,
      zero_mul,smul_zero,zero_add] at he
    exact he
  intro x hx
  obtain ⟨y,hy⟩ := h.ker ⟨x,hk x.property⟩ hx
  have he : q • (y:A)=(x:A) := congrArg Subtype.val hy
  have hm' := H.add_mem (H.zsmul_mem (show q • (y:A)∈ H by rw [he];exact x.property) a)
    (H.zsmul_mem (hm _ y.property) b)
  rw [eq] at hm'
  exact ⟨⟨y,hm'⟩,Subtype.ext he⟩

end OrderMap

namespace Index
variable {r : ℕ} (L : Index I r)

def child : AddSubgroup A := L.val.map I.subtype

theorem membership (x : I) : (x:A) ∈ child L ↔ x∈L.val := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact (Subtype.ext he : y=x) ▸ hy
  exact fun hx => ⟨x,hx,rfl⟩

theorem le : child L ≤ I := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem contains (x : A) (hx : x∈I) : r • x∈child L := by
  obtain ⟨g⟩ := L.property
  let y : I := ⟨x,hx⟩
  refine ⟨r • y,?_,rfl⟩
  apply (QuotientAddGroup.eq_zero_iff (N:=L.val) (r • y)).mp
  exact g.injective (by rw [map_zero,QuotientAddGroup.mk_nsmul,map_nsmul,nsmul_eq_mul,
    ZMod.natCast_self,zero_mul])

theorem fresh {e : OrderMap A f q} (h : e.Fresh I) (hn : q.Coprime r) :
    e.Fresh (child L) := h.restrict (le L) (contains L) hn

end Index

open Index
namespace OrderMap
variable {e : OrderMap A f q}

theorem red_order (e : OrderMap A f q) (x : A) :
    (e.red x).im=0 ↔ Suborder q x := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective (e.red x).re
    have he : e.red (x-z)=0 := by
      rw [map_sub,map_intCast,sub_eq_zero]
      rw [← map_intCast (algebraMap (ZMod q) (Res f q)),hz]
      exact QuadraticAlgebra.ext rfl h
    obtain ⟨w,hw⟩ := e.divides _ he
    exact ⟨z,w,by rw [←hw];abel⟩
  rintro ⟨z,w,rfl⟩
  rw [map_add,map_intCast,map_mul,e.red_cast,zero_mul,add_zero,
    ←map_intCast (algebraMap (ZMod q) (Res f q))]
  rfl

variable [NoRoot f q]

theorem direction (h : e.Fresh I) (L : Index I q) :
    ∃ u : (Res f q)ˣ, ∀ x : A, x ∈ child L ↔ x∈I ∧
      ((u:Res f q)*e.red x).im=0 := by
  obtain ⟨u,rfl⟩ := e.onto_axis h L
  refine ⟨u,fun x => ?_⟩
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,hy⟩
  exact fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩

theorem hull (h : e.Fresh I) (L : Index I q) :
    Ideal.span (child L : Set A) = Ideal.span (I:Set A) := by
  apply le_antisymm (Ideal.span_mono (Index.le L))
  apply Ideal.span_le.mpr
  intro x hx
  obtain ⟨u,hu⟩ := direction h L
  obtain ⟨y,hy⟩ := h.lifts (↑u⁻¹)
  have hy' : (y:A) ∈ child L := (hu _).mpr
    ⟨y.property, by rw [hy,Units.mul_inv,im_one]⟩
  obtain ⟨w,hw⟩ := e.onto u
  obtain ⟨b,hb⟩ := e.divides (1-w*y) (by rw [map_sub,map_one,map_mul,hy,hw,Units.mul_inv,sub_self])
  let J := Ideal.span (child L : Set A)
  have hyJ : (y:A) ∈ J := Ideal.subset_span hy'
  have hxJ : (q:A)*x ∈ J := by
    apply Ideal.subset_span
    change (q:A)*x ∈ child L
    simpa only [nsmul_eq_mul] using Index.contains L x hx
  have hx' : x = (w*x)*(y:A) + b*(q*x) := by linear_combination x*hb
  rw [hx']
  exact J.add_mem (J.mul_mem_left _ hyJ) (J.mul_mem_left _ hxJ)

theorem vertical [IsDomain A] [CharZero A] (h : e.Fresh I)
    (L : Index I q) (z : A) :
    Stable (child L) z ↔ Stable I z ∧ Suborder q z := by
  obtain ⟨u,hu⟩ := direction h L
  rw [←e.red_order]
  constructor
  · intro hs
    constructor
    · intro x hx
      have hq : (q:A)*(z*x) ∈ I := Index.le L (by
        rw [mul_left_comm (q:A),←nsmul_eq_mul]
        exact hs _ (Index.contains L x hx))
      obtain ⟨y,hy⟩ := h.ker ⟨_,hq⟩ (by
        change e.red ((q:A)*(z*x))=_
        rw [map_mul,e.red_cast,zero_mul])
      have he : (q:A)*y=(q:A)*(z*x) := by
        simpa [nsmul_eq_mul] using congrArg Subtype.val hy
      exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out (p:=q.Prime)).ne_zero) he) ▸
        y.property
    obtain ⟨x,hx⟩ := h.lifts (↑u⁻¹)
    have hh := ((hu _).mp (hs x ((hu _).mpr
       ⟨x.property,by rw [hx,Units.mul_inv,im_one]⟩))).2
    rwa [map_mul,hx,mul_left_comm (u:Res f q),Units.mul_inv,mul_one] at hh
  rintro ⟨hs,hz⟩ x hx
  obtain ⟨hy,hx'⟩ := (hu x).mp hx
  refine (hu _).mpr ⟨hs x hy,?_⟩
  rw [map_mul,mul_left_comm (u:Res f q),im_mul,hz,hx']
  ring

end OrderMap

open OrderMap
open scoped nonZeroDivisors

variable {e : OrderMap A f q} (πN : A →+* ZMod N) (o : Oriented A f)

omit [Fact q.Prime] in
theorem covered_child (L : Index I q) (hc : covered πN I) (hn : q.Coprime N) :
    covered πN (child L) := by
  intro u
  obtain ⟨x,hx,hx'⟩ := hc ((q:ZMod N)⁻¹*u)
  refine ⟨q*x,by simpa [nsmul_eq_mul] using Index.contains L x hx,?_⟩
  rw [map_mul,map_natCast,hx',←mul_assoc,ZMod.coe_mul_inv_eq_one _ hn,one_mul]

omit [Fact q.Prime] in
theorem correct_level (L : Index I q) (hc : covered πN I) (hn : q.Coprime N) :
    Nonempty (ZMod N ≃+ (isogeny πN o (child L)).ker) :=
  exact_level πN o (covered_child πN L hc hn)

theorem level_fresh (h : e.Fresh I) (hn : q.Coprime N) :
    e.Fresh (level πN I) := by
  refine h.restrict inf_le_left (fun x hx => ?_) hn
  exact ⟨I.nsmul_mem hx N,by
    change πN (N • x)=0
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]⟩

variable [NoRoot f q]

theorem same (h : e.Fresh I) (hn : q.Coprime N) (t : Torus f q) :
    level πN (child (e.orbit h t)) =
      child (e.orbit (level_fresh πN h hn) t) := by
  let u := Quotient.out t
  have claim {J : AddSubgroup A} (k : e.Fresh J) (x : A) :
      x∈child (e.orbit k t) ↔ x∈J ∧ ((u:Res f q)*e.red x).im=0 := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · intro hx; exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  ext x
  rw [level,AddSubgroup.mem_inf,claim,claim,level,AddSubgroup.mem_inf]
  tauto

theorem distinct [IsDedekindDomain A] {J : (Ideal A)⁰}
    (hu : ∀ u : A, IsUnit u → u=1 ∨ u= -1)
    (he : Ideal.span (I:Set A)=J.val) (h : e.Fresh I) :
    Function.Injective (fun t => point πN o (child (e.orbit h t))) := by
  intro x y hxy
  have hx := (hull h (e.orbit h x)).trans he
  have hy := (hull h (e.orbit h y)).trans he
  obtain ⟨a,b,ha,_,hab⟩ := point_fraction πN o (nonempty_of_hull hx) hxy
  have eq := recover_line hu hx hy ha hab
  apply (e.orbit h).injective
  apply Subtype.ext
  ext z
  rw [← membership,←membership,eq]

end DotsCurve.Center.Receiver.CM.Cartan
#print axioms DotsCurve.Center.Receiver.CM.Cartan.Index.fresh
#print axioms DotsCurve.Center.Receiver.CM.Cartan.OrderMap.hull
#print axioms DotsCurve.Center.Receiver.CM.Cartan.OrderMap.vertical
#print axioms DotsCurve.Center.Receiver.CM.Cartan.correct_level
#print axioms DotsCurve.Center.Receiver.CM.Cartan.same
#print axioms DotsCurve.Center.Receiver.CM.Cartan.distinct

/-! CP275. A direct integral trace calculation for the radical q^(1/d)
in the absolute Galois group of Q. This avoids any assumption
of an inertia orbit formula or of a local CM reciprocity law. -/
noncomputable section
namespace DotsCurve.TameLine
open G5.AstraFrob NumberField MulAction Finset
open scoped Classical Pointwise
variable {q d : ℕ} {z x : ZI}

abbrev Faces (z : ZI) := ↥(orbit GI z)

theorem finite_faces (z : ZI) : Set.Finite (orbit GI z) := by
  let : TopologicalSpace ZI := ⊥
  let : DiscreteTopology ZI := ⟨rfl⟩
  let : ContinuousSMul GI ZI := integer_continuous
  have h : Continuous (fun g : GI => g • z) := continuous_id.smul continuous_const
  exact (isCompact_range h).finite_of_discrete

scoped instance (z : ZI) : Fintype (Faces z) := (finite_faces z).fintype

def baseFace (z : ZI) : Faces z := ⟨z,mem_orbit_self _⟩

def lift (w : Faces z) : GI := Classical.choose (mem_orbit_iff.mp w.property)

theorem apply_lift (w : Faces z) : lift w • z=w.val :=
  Classical.choose_spec (mem_orbit_iff.mp w.property)

def shiftFace (g : GI) (w : Faces z) : Faces z :=
  ⟨g • w.val,mem_orbit_iff.mpr ⟨g*lift w,by rw [mul_smul,apply_lift]⟩⟩

def permute (g : GI) : Equiv.Perm (Faces z) where
  toFun := shiftFace g
  invFun := shiftFace g⁻¹
  left_inv w := Subtype.ext (inv_smul_smul g w.val)
  right_inv w := Subtype.ext (smul_inv_smul g w.val)

theorem permute_val (g : GI) (w : Faces z) : (permute g w).val=g • w.val := rfl

theorem face_pow (hz : z^d=(q:ZI)) (w : Faces z) : w.val^d=(q:ZI) := by
  rw [←apply_lift w,←i_pow,hz,i_nat]

theorem moved_lift (hx : ∀ h : stabilizer GI z, h.val • x=x) (w : Faces z)
    (g : GI) : g • (lift w • x)=lift (permute g w) • x := by
  rw [←mul_smul]
  exact coset_value hx _ _ (by rw [mul_smul,apply_lift,apply_lift,permute_val])

def tr (z x : ZI) (j : ℕ) := ∑ w : Faces z, w.val^j*(lift w • x)

theorem fixed (hx : ∀ h : stabilizer GI z, h.val • x=x) (j : ℕ) (g : GI) :
    g • tr z x j=tr z x j := by
  unfold tr
  rw [Finset.smul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (permute g : Equiv.Perm (Faces z))
    (fun w => w.val^j*(lift w • x)))
  exact Finset.sum_congr rfl fun w _ => by
    rw [i_mul,i_pow,moved_lift hx,permute_val]

theorem orbit_formula (hz : z^d=(q:ZI))
    (hx : ∀ h : stabilizer GI z, h.val • x=x) :
    ∑ j ∈ range d, tr z x j*z^(d-1-j) = z^(d-1)*((d:ZI)*x) := by
  have he (w : Faces z) :
      ∑ j ∈ range d, (w.val^j*(lift w • x))*z^(d-1-j) =
      (∑ j ∈ range d, w.val^j*z^(d-1-j))*(lift w • x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [tr,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_eq_single (baseFace z)]
  · have hb : lift (baseFace z) • x=x := hx ⟨_,apply_lift _⟩
    rw [he,hb]
    change (∑ j ∈ range d, z^j*z^(d-1-j))*x=_
    rw [geom_sum₂_self];ring
  · intro w _ hw
    have hn : w.val-z≠0 := sub_ne_zero.mpr (fun he => hw (Subtype.ext he))
    have hs := geom_sum₂_mul w.val z d
    rw [face_pow hz,hz,sub_self] at hs
    rw [he,(mul_eq_zero.mp hs).resolve_right hn,zero_mul]
  · simp

variable {k : Type*} [Field k] (ρ : ZI →+* k) [CharP k q]

theorem face_zero (hz : z^d=(q:ZI)) (w : Faces z) : ρ w.val=0 := by
  apply eq_zero_of_pow_eq_zero (n:=d)
  rw [←map_pow,face_pow hz,map_natCast,CharP.cast_eq_zero]

include ρ

theorem trace_div (hz : z^d=(q:ZI))
    (hx : ∀ h : stabilizer GI z, h.val • x=x) {j : ℕ} (hj : j≠0) :
    (q:ZI) ∣ tr z x j := by
  obtain ⟨a,ha⟩ := int_of_fixed _ (fixed hx j)
  have hr : (a:k)=0 := by
    rw [←map_intCast ρ,ha,tr,map_sum]
    apply sum_eq_zero
    intro w _
    rw [map_mul,map_pow,face_zero ρ hz,zero_pow hj,zero_mul]
  have hv := (CharP.intCast_eq_zero_iff k q a).mp hr
  rw [←ha]
  simpa using map_dvd (Int.castRingHom ZI) hv

theorem trace_residue (hp : 0<q) (hd : 0<d) (hz : z^d=(q:ZI))
    (hx : ∀ h : stabilizer GI z, h.val • x=x) :
    z ∣ (d:ZI)*x-tr z x 0 := by
  have h0 : z≠0 := by
    intro he
    rw [he,zero_pow hd.ne'] at hz
    exact Nat.cast_ne_zero.mpr hp.ne' hz.symm
  have he := orbit_formula hz hx
  have hsum : (q:ZI) ∣ ∑ j ∈ (range d).erase 0, tr z x j*z^(d-1-j) := by
    refine dvd_sum (fun j hj => dvd_mul_of_dvd_left ?_ _)
    exact trace_div ρ hz hx (mem_erase.mp hj).1
  rw [sum_erase_eq_sub (mem_range.mpr hd),he,Nat.sub_zero,
    mul_comm (tr z x 0),←mul_sub,←hz] at hsum
  have hpow : z^d=z^(d-1)*z := by rw [←pow_succ,Nat.sub_add_cancel hd]
  rw [hpow] at hsum
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ h0)).mp hsum

theorem unchanged (hp : 0<q) (hd : 0<d) (hcop : ¬q ∣ d) (hz : z^d=(q:ZI))
    (hx : ∀ h : stabilizer GI z, h.val • x=x) (g : GI) :
    ρ (g • x)=ρ x := by
  obtain ⟨w,hw⟩ := trace_residue ρ hp hd hz hx
  have he (t : GI) : (d:k)*ρ (t • x) = ρ (tr z x 0) := by
    have h := congrArg (fun a : ZI => ρ (t • a)) hw
    change ρ (t • ((d:ZI)*x-tr z x 0)) = ρ (t • (z*w)) at h
    have hr : ρ (t • z) = 0 := face_zero ρ hz ⟨_,mem_orbit_iff.mpr ⟨t,rfl⟩⟩
    rw [smul_sub,i_mul,i_nat,fixed hx,i_mul,map_sub,map_mul,map_natCast,
      map_mul,hr,zero_mul] at h
    exact sub_eq_zero.mp h
  apply mul_left_cancel₀ (show (d:k)≠0 from fun h => hcop ((CharP.cast_eq_zero_iff _ q d).mp h))
  simpa using (he g).trans (he 1).symm

end DotsCurve.TameLine
#print axioms DotsCurve.TameLine.unchanged

/-! CP276. All global conjugates are realised in the inertia
group of the prescribed place, not merely at a conjugate place.
The lower bound for their number needs no irreducibility lemma. -/
noncomputable section
namespace DotsCurve.TameLine
open G5.AstraFrob NumberField MulAction Finset
open scoped Classical Pointwise
variable {q d : ℕ} {z x : ZI}

variable {k : Type} [Field k] (ρ : ZI →+* k) [Fact q.Prime] [CharP k q]

theorem radical (q d : ℕ) (hd : 0<d) : ∃ z : ZI, z^d=(q:ZI) := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (q:AA) hd
  have hi : IsIntegral ℤ y := IsIntegral.of_pow hd (by rw [hy]; exact isIntegral_natCast _)
  exact ⟨⟨y,hi⟩,RingOfIntegers.ext (by
    change y^d=algebraMap ZI AA (q:ZI)
    rw [map_natCast,hy])⟩

theorem lower (hz : z^d=(q:ZI)) : d ≤ Fintype.card (Faces z) := by
  let S := ∏ w : Faces z, w.val
  have hs (g : GI) : g • S=S := by
    change (MulSemiringAction.toRingHom GI ZI g) S=S
    unfold S
    rw [map_prod]
    exact Equiv.prod_comp (permute g : Equiv.Perm (Faces z)) (fun w => w.val)
  obtain ⟨a,ha⟩ := int_of_fixed S hs
  have he : (a:ZI)^d=(q:ZI)^Fintype.card (Faces z) := by
    rw [ha]
    unfold S
    rw [←Finset.prod_pow]
    simp only [face_pow hz,Finset.prod_const,Finset.card_univ]
  have he' : a^d=(q:ℤ)^Fintype.card (Faces z) := by exact_mod_cast he
  have hn : a.natAbs^d=q^Fintype.card (Faces z) := by simpa using congrArg Int.natAbs he'
  have hp := Fact.out (p:=q.Prime)
  have hc : Fintype.card (Faces z) ≠ 0 :=
    (Fintype.card_pos_iff.mpr ⟨baseFace z⟩).ne'
  have hqa : q∣a.natAbs := hp.dvd_of_dvd_pow (show q ∣ a.natAbs^d by
    rw [hn]; exact dvd_pow_self _ hc)
  apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
  apply Nat.le_of_dvd (pow_pos hp.pos _)
  rw [←hn]
  exact pow_dvd_pow_of_dvd hqa d

theorem lift_inertia (hd : 0<d) (hcop : ¬q ∣ d) (hz : z^d=(q:ZI)) (w : Faces z) :
    ∃ g : GI, (∀ x : ZI, ρ (g • x)=ρ x) ∧ g • z=w.val := by
  let : TopologicalSpace ZI := ⊥
  let : DiscreteTopology ZI := ⟨rfl⟩
  let : ContinuousSMul GI ZI := integer_continuous
  have hH : IsOpen (stabilizer GI z : Set GI) := stabilizer_isOpen GI z
  have : CompactSpace (stabilizer GI z) :=
    isCompact_iff_compactSpace.mp ((stabilizer GI z).isClosed_of_isOpen hH).isCompact
  let Q := RingHom.ker ρ
  let _ : Q.IsPrime := RingHom.ker_isPrime ρ
  have hQ (x y : ZI) : Ideal.Quotient.mk Q x=Ideal.Quotient.mk Q y ↔ ρ x=ρ y := by
    rw [←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    change ρ (x-y)=0 ↔ _
    rw [map_sub,sub_eq_zero]
  obtain ⟨u,hu⟩ := inertia_adjust (stabilizer GI z) Q (lift w)
    (fun x hx => (hQ _ _).mpr (unchanged ρ (Fact.out (p:=q.Prime)).pos hd hcop hz hx _))
  refine ⟨lift w*u.val,fun x => (hQ _ _).mp (hu x),?_⟩
  rw [mul_smul,show u.val • z = z from u.property,apply_lift]

end DotsCurve.TameLine
#print axioms DotsCurve.TameLine.lower
#print axioms DotsCurve.TameLine.lift_inertia
