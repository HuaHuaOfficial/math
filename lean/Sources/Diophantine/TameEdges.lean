import DotsCartanRadical
import DotsOddInertia
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import DotsCube

/-! CP277. A single projective invariant of valuation 1/(ℓ+1)
forces the full nonsplit inertia orbit at the selected prime.
No assumed nonvanishing of any Kolyvagin class enters. -/
noncomputable section
namespace DotsCurve.TameLine
open G5.AstraFrob NumberField MulAction Finset
open scoped Classical Pointwise
variable {q d : ℕ} {z : ZI}

open Good AstraSelmer Center
variable {k : Type} [Field k] {ρ : ZI →+* k} {x y : AA} {u : k}

theorem power (h : Sp ρ x u) (n : ℕ) : Sp ρ (x^n) (u^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Sp.one ρ
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem total {M : Type*} (s : Finset M) (f : M → AA) (g : M → k)
    (h : ∀ i ∈ s, Sp ρ (f i) (g i)) : Sp ρ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact Sp.zero ρ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

variable [Fact q.Prime] [CharP k q]

include q in
theorem unit_of_pow (hd : 0<d) (hx : Sp ρ (x^d) u) (hu : u ≠ 0) :
    ∃ t : k, t ≠ 0 ∧ Sp ρ x t := by
  have hn : x ≠ 0 := by
    intro he
    rw [he,zero_pow hd.ne'] at hx
    exact hu (hx.unique (Sp.zero ρ))
  rcases valuation (ℓ:=q) ρ x with hy|hy
  · obtain ⟨v,hv⟩ := mem_store.mp hy
    exact ⟨v,fun he => hu ((hx.unique (power hv d)).trans (by rw [he,zero_pow hd.ne'])),hv⟩
  obtain ⟨v,hv⟩ := mem_store.mp hy
  have h := hx.mul (power hv d)
  rw [←mul_pow,mul_inv_cancel₀ hn,one_pow] at h
  have hv' : v ≠ 0 := by
    intro h0
    have ho := h.unique (Sp.one ρ)
    rw [h0,zero_pow hd.ne',mul_zero] at ho
    exact zero_ne_one ho
  exact ⟨v⁻¹,inv_ne_zero hv',by simpa only [inv_inv] using hv.inv hv'⟩

omit [Fact q.Prime] in
theorem separate (hcop : ¬q ∣ d) (hx : Sp ρ x u) (hy : Sp ρ y u)
    (hu : u≠0) (he : x^d=y^d) : x=y := by
  by_contra hn
  have hz := geom_sum₂_mul x y d
  rw [he,sub_self] at hz
  have hh := total (Finset.range d) (fun i => x^i*y^(d-1-i)) (fun i => u^i*u^(d-1-i))
    (fun i _ => (power hx _).mul (power hy _))
  rw [(mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn),geom_sum₂_self] at hh
  have hn' : (d:k)≠0 := fun h => hcop ((CharP.cast_eq_zero_iff k q d).mp h)
  exact (mul_ne_zero hn' (pow_ne_zero _ hu)) (hh.unique (Sp.zero ρ))

def Slope (ρ : ZI →+* k) (q d : ℕ) (s : AA) :=
  ∃ u : k, u ≠ 0 ∧ Sp ρ (s^d / (q:AA)) u

theorem separates (hd : 0<d) (hcop : ¬q∣d) (hz : z^d=(q:ZI))
    {s : AA} (hs : Slope ρ q d s) {g r : GI} (hg : Inertia ρ g) (hr : Inertia ρ r)
    (he : g s=r s) : g • z=r • z := by
  let a := algebraMap ZI AA z
  let b := s/a
  obtain ⟨u,hu,hs'⟩ := hs
  have ha : a^d=(q:AA) := by
    unfold a
    rw [←map_pow,hz,map_natCast]
  have hb : b^d=s^d/(q:AA) := by rw [show b=s/a from rfl,div_pow,ha]
  rw [←hb] at hs'
  obtain ⟨v,hv,hb'⟩ := unit_of_pow (q:=q) hd hs' hu
  have h0 : b≠0 := by
    intro h
    rw [h] at hb'
    exact hv (hb'.unique (Sp.zero ρ))
  have hj : g b=r b := by
    apply separate (ρ:=ρ) (u:=v) hcop (hb'.transfer (σ:=g) (RingHom.id k) hg)
      (hb'.transfer (σ:=r) (RingHom.id k) hr) hv
    rw [←map_pow,←map_pow,hb,map_div₀,map_div₀,map_pow,map_pow,he,map_natCast,map_natCast]
  have ha0 : a≠0 := fun h => h0 (by rw [show b=s/a from rfl,h,div_zero])
  have hi : b*a=s := div_mul_cancel₀ _ ha0
  rw [←hi,map_mul,map_mul,hj] at he
  apply RingOfIntegers.ext
  change g a=r a
  exact mul_left_cancel₀ ((map_ne_zero_iff r r.injective).mpr h0) he

variable {χ : Quad ℚ} {p : ℕ}

def inertiaOver (χ : Quad ℚ) (ρ : ZI →+* k) : Subgroup (cutGroup χ) where
  carrier := {g | Inertia ρ g.val}
  one_mem' := fun x => by change ρ ((1:GI) • x)=_;rw [one_smul]
  mul_mem' {g r} hg hr x := by
    change Inertia ρ g.val at hg
    change Inertia ρ r.val at hr
    change ρ ((g.val*r.val) • x)=_
    rw [mul_smul,hg,hr]
  inv_mem' {g} hg x := by
    change Inertia ρ g.val at hg
    change ρ (g.val⁻¹ • x)=_
    rw [←hg (g.val⁻¹ • x),smul_inv_smul]

theorem onto {T : Type*} (ψ : inertiaOver χ ρ → T)
    (hp : 0<p) (hq : 2<q) (hb : p<q) (hχ : Cuts (-(p:ℚ)) χ)
    (hd : 0<d) (hcop : ¬q∣d) {s : AA} (hs : Slope ρ q d s)
    (hid : ∀ g r, ψ g=ψ r → g.val.val s=r.val.val s)
    (hc : Nat.card T=d) : Function.Surjective ψ := by
  obtain ⟨z,hz⟩ := radical q d hd
  have hx (w : Faces z) : ∃ g : inertiaOver χ ρ, g.val.val • z=w.val := by
    obtain ⟨g,hg,he⟩ := lift_inertia ρ hd hcop hz w
    exact ⟨⟨⟨g,Derivative.Distribution.in_cut hp hq hb hχ (ρ:=ρ) hg⟩,hg⟩,he⟩
  choose t ht using hx
  have hi : Function.Injective (ψ ∘ t) := by
    intro a b hab
    have he := separates hd hcop hz hs (g:=(t a).val.val) (r:=(t b).val.val)
      (t a).property (t b).property (hid _ _ hab)
    rw [ht,ht] at he
    exact Subtype.ext he
  let _ : Finite T := Nat.finite_of_card_ne_zero (by rw [hc];exact hd.ne')
  let _ : Fintype T := Fintype.ofFinite T
  have hcard : Fintype.card (Faces z)=Fintype.card T := by
    apply Nat.le_antisymm (Fintype.card_le_of_injective _ hi)
    rw [←Nat.card_eq_fintype_card,hc]
    exact lower hz
  intro x
  obtain ⟨w,hw⟩ := ((Fintype.bijective_iff_injective_and_card (ψ ∘ t)).mpr ⟨hi,hcard⟩).2 x
  exact ⟨t w,hw⟩

end DotsCurve.TameLine
#print axioms DotsCurve.TameLine.unit_of_pow
#print axioms DotsCurve.TameLine.separates
#print axioms DotsCurve.TameLine.onto

/-! CP278. An additive action on the two-dimensional CM torsion.
Commutation with the single CM endomorphism on one generator
forces the whole nonsplit torus action.  Neither irreducibility
of the inertia action nor an image index is an assumption. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Cartan
open G5.AstraFrob AstraSelmer TameLine QuadraticAlgebra
open scoped Classical
variable {N p q : ℕ} {f : Form p N} {χ : Quad ℚ} {k : Type} [Field k]
    {ρ : ZI →+* k} {M : Type*} [AddCommGroup M]


structure Line (f : Form p N) (q : ℕ) (M : Type*) [AddCommGroup M]
    (χ : Quad ℚ) (ρ : ZI →+* k) where
  basis : Res f q ≃+ M
  action : inertiaOver χ ρ →* AddMonoid.End M
  central : ∀ g, action g (basis omega)=basis (omega*basis.symm (action g (basis 1)))

namespace Line
variable (L : Line f q M χ ρ)

def first (g : inertiaOver χ ρ) : Res f q := L.basis.symm (L.action g (L.basis 1))

theorem first_one : L.first 1=1 := by rw [first,map_one];exact L.basis.symm_apply_apply _

variable [Fact q.Prime]

theorem applied (g : inertiaOver χ ρ) (x : Res f q) :
    L.action g (L.basis x)=L.basis (x*L.first g) := by
  have hx : x.re.val • (1:Res f q)+x.im.val • (omega:Res f q)=x := by
    rw [←Nat.cast_smul_eq_nsmul (ZMod q),←Nat.cast_smul_eq_nsmul (ZMod q) x.im.val,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,re_smul_add_im_smul]
  calc
    L.action g (L.basis x) =
        L.action g (L.basis (x.re.val • (1:Res f q)+x.im.val • (omega:Res f q))) :=
          by rw [hx]
    _ = L.basis ((x.re.val • (1:Res f q)+x.im.val • (omega:Res f q))*L.first g) := by
      rw [add_mul,smul_mul_assoc,smul_mul_assoc,one_mul]
      simp only [map_add,map_nsmul,first,AddEquiv.apply_symm_apply,L.central]
    _ = L.basis (x*L.first g) := by rw [hx]

theorem first_mul (g r : inertiaOver χ ρ) : L.first (g*r)=L.first g*L.first r := by
  apply L.basis.injective
  calc
    L.basis (L.first (g*r))=L.action g (L.action r (L.basis 1)) := by
      rw [first,AddEquiv.apply_symm_apply]
      exact DFunLike.congr_fun (map_mul L.action g r) (L.basis 1)
    _ = L.action g (L.basis (L.first r)) := by rw [first,AddEquiv.apply_symm_apply]
    _ = L.basis (L.first g*L.first r) := by rw [L.applied,mul_comm (L.first r) (L.first g)]

def coefficient : inertiaOver χ ρ →* (Res f q)ˣ where
  toFun g := ⟨L.first g,L.first g⁻¹,by rw [←first_mul,mul_inv_cancel,first_one],
    by rw [←first_mul,inv_mul_cancel,first_one]⟩
  map_one' := Units.ext L.first_one
  map_mul' g r := Units.ext (L.first_mul g r)

/-- Lines were labelled by their annihilating row, hence inversion. -/
def project : inertiaOver χ ρ →* Torus f q :=
  (image f q).comp (L.coefficient⁻¹)

theorem fixed_line (g : inertiaOver χ ρ) (h : L.project g=1) :
    ∃ n : ℕ, L.action g (L.basis 1)=n • L.basis 1 := by
  have he : image f q (L.coefficient g)=1 := by
    change image f q ((L.coefficient g)⁻¹)=1 at h
    rwa [map_inv,inv_eq_one] at h
  obtain ⟨v,hv⟩ := (QuotientGroup.eq_one_iff (N:=(scalar f q).range)
    (L.coefficient g)).mp he
  have ha : L.first g=algebraMap (ZMod q) (Res f q) (v:ZMod q) :=
    congrArg Units.val hv.symm
  refine ⟨v.val.val,?_⟩
  rw [applied,one_mul,ha,←map_nsmul]
  congr 1
  rw [←Nat.cast_smul_eq_nsmul (ZMod q),ZMod.natCast_zmod_val,Algebra.smul_def,mul_one]

theorem project_surjective [NoRoot f q] [CharP k q] (hp : 0<p) (hq : 2<q) (hb : p<q)
    (hχ : Cuts (-(p:ℚ)) χ) {s : AA} (hs : Slope ρ q (q+1) s)
    (hi : ∀ g : inertiaOver χ ρ, (∃ n : ℕ, L.action g (L.basis 1)=n • L.basis 1) →
      g.val.val s=s) : Function.Surjective L.project := by
  have hq' : ¬q∣q+1 := fun h =>
    (show ¬q∣1 from fun h1 => (show 1<q by omega).not_ge (Nat.le_of_dvd Nat.one_pos h1))
      ((Nat.dvd_add_right (dvd_refl q)).mp h)
  refine TameLine.onto L.project hp hq hb hχ (Nat.succ_pos q) hq' hs ?_ card
  intro g r h
  have hv := hi (r⁻¹*g) (L.fixed_line _ (by rw [map_mul,map_inv,h,inv_mul_cancel]))
  apply r.val.val.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  exact hv

end Line
end DotsCurve.Center.Receiver.CM.Cartan
#print axioms DotsCurve.Center.Receiver.CM.Cartan.Line.applied
#print axioms DotsCurve.Center.Receiver.CM.Cartan.Line.fixed_line
#print axioms DotsCurve.Center.Receiver.CM.Cartan.Line.project_surjective

/-! CP279.  Transport the actual child sublattice to a subgroup
of the geometric q-torsion via the chosen uniformization.
The inverse torus convention is proved, not postulated. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Cartan.Line
open G5.AstraFrob AstraSelmer TameLine QuadraticAlgebra
open scoped Classical
variable {N p q : ℕ} {f : Form p N} {χ : Quad ℚ} {k : Type} [Field k]
    {ρ : ZI →+* k} {M : Type*} [AddCommGroup M] {A : Type} [CommRing A]
    {I : AddSubgroup A} [Fact q.Prime]
variable (L : Line f q M χ ρ) {e : OrderMap A f q}

def row (e : OrderMap A f q) (i : Index I q) : AddSubgroup M :=
  i.val.map (L.basis.toAddMonoidHom.comp (e.red.toAddMonoidHom.comp I.subtype))

theorem row_mem (h : e.Fresh I) (u : (Res f q)ˣ) (x : Res f q) :
    L.basis x ∈ L.row e (e.axis h u) ↔ ((u:Res f q)*x).im=0 := by
  constructor
  · rintro ⟨y,hy,he⟩
    change L.basis (e.red y)=L.basis x at he
    rw [←L.basis.injective he]
    exact hy
  · intro hx
    obtain ⟨v,hv⟩ := h.lifts x
    refine ⟨v,?_,?_⟩
    · change ((u:Res f q)*e.red v).im=0
      rwa [hv]
    · exact congrArg L.basis hv

variable [NoRoot f q]

theorem transformed (h : e.Fresh I) (g : inertiaOver χ ρ)
    (t : Torus f q) (x : M) :
    L.action g x ∈ L.row e (e.orbit h (L.project g*t)) ↔
      x ∈ L.row e (e.orbit h t) := by
  obtain ⟨u,rfl⟩ : ∃ u : (Res f q)ˣ, image f q u=t := ⟨_,Quotient.out_eq t⟩
  obtain ⟨y,rfl⟩ := L.basis.surjective x
  have hp : L.project g=image f q (L.coefficient g)⁻¹ := rfl
  rw [hp,←map_mul,e.orbit_image,e.orbit_image,L.applied,L.row_mem,L.row_mem]
  have he : ((↑(L.coefficient g)⁻¹:Res f q)*(u:Res f q))*(y*L.first g)=(u:Res f q)*y := by
    calc
      _ = ((↑(L.coefficient g)⁻¹:Res f q)*L.first g)*((u:Res f q)*y) := by ring
      _ = _ := by
        change ((↑(L.coefficient g)⁻¹:Res f q)*(L.coefficient g : Res f q))*_=_
        rw [Units.inv_mul,one_mul]
  change (((↑(L.coefficient g)⁻¹:Res f q)*(u:Res f q))*(y*L.first g)).im=0 ↔ _
  rw [he]

theorem row_image (h : e.Fresh I) (g : inertiaOver χ ρ) (t : Torus f q) :
    (L.row e (e.orbit h t)).map (L.action g)=L.row e (e.orbit h (L.project g*t)) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (L.transformed h g t y).mpr hy
  intro hx
  have he : L.action g (L.action g⁻¹ x)=x := by
    change (L.action g*L.action g⁻¹) x=x
    rw [←map_mul,mul_inv_cancel,map_one,AddMonoid.End.one_apply]
  exact ⟨_,(L.transformed h g t _).mp (he.symm ▸ hx),he⟩

theorem row_inj (h : e.Fresh I) :
    Function.Injective (fun i : Index I q => L.row e i) := by
  intro i j he
  obtain ⟨u,rfl⟩ := e.onto_axis h i
  obtain ⟨v,rfl⟩ := e.onto_axis h j
  apply Subtype.ext
  ext x
  change ((u:Res f q)*e.red x).im=0 ↔ ((v:Res f q)*e.red x).im=0
  rw [←L.row_mem h,←L.row_mem h]
  rw [show L.row e (e.axis h u)=L.row e (e.axis h v) from he]

end DotsCurve.Center.Receiver.CM.Cartan.Line
#print axioms DotsCurve.Center.Receiver.CM.Cartan.Line.row_image
#print axioms DotsCurve.Center.Receiver.CM.Cartan.Line.row_inj

/-! CP280. Pick a single genuine inertia element before any
old level, marked curve, edge, or CM point is named. -/
noncomputable section
namespace DotsCurve.TameLine
open G5.AstraFrob AstraSelmer Center Good
open scoped Classical
variable {k : Type} [Field k] {ρ : ZI →+* k} {q d p : ℕ} {χ : Quad ℚ}

theorem lifts_generator {G A B : Type*} [Group G] [Group A] [Group B] [Finite A]
    (u : G →* A) (v : G →* B) (hu : Function.Surjective u) (hv : Function.Surjective v)
    (hc : Nat.card A=Nat.card B) (h : ∀ x y, u x=u y → v x=v y)
    {g : G} (hg : ∀ b, b ∈ Subgroup.zpowers (v g)) :
    ∀ a, a ∈ Subgroup.zpowers (u g) := by
  choose t ht using hu
  have e (x : G) : v (t (u x))=v x := h _ _ (ht _)
  have onto' : Function.Surjective (v ∘ t) := by
    intro b
    obtain ⟨x,rfl⟩ := hv b
    exact ⟨u x,e _⟩
  have hi := ((Nat.bijective_iff_surjective_and_card (v ∘ t)).mpr ⟨onto',hc⟩).1
  intro a
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (v (t a)))
  refine Subgroup.mem_zpowers_iff.mpr ⟨n,?_⟩
  apply hi
  rw [Function.comp_apply,Function.comp_apply,←map_zpow,e,map_zpow,hn]

def Universal (q d : ℕ) (σ : inertiaOver χ ρ) : Prop :=
  ∀ {T : Type} [Group T] (ψ : inertiaOver χ ρ →* T), Nat.card T=d →
    ∀ {s : AA}, Slope ρ q d s →
      (∀ g : inertiaOver χ ρ, ψ g=1 → g.val.val s=s) →
      ∀ t, t ∈ Subgroup.zpowers (ψ σ)

variable [Fact q.Prime] [CharP k q]

theorem residue_character (hd : 0<d) {a : AA} (ha : a^d=(q:AA))
    (χ : Quad ℚ) (ρ : ZI →+* k) :
    ∃ ξ : inertiaOver χ ρ →* rootsOfUnity d k, ∀ g,
      Sp ρ (g.val.val a/a) ((ξ g).val.val) := by
  have hq := (Fact.out (p:=q.Prime)).ne_zero
  have he (r : GI) : (r a/a)^d=1 := by
    rw [div_pow,←map_pow,ha,map_natCast,div_self (Nat.cast_ne_zero.mpr hq)]
  have hn : a≠0 := by
    intro h
    rw [h,zero_pow hd.ne'] at ha
    exact (Nat.cast_ne_zero.mpr hq : (q:AA)≠0) ha.symm
  have each (g : inertiaOver χ ρ) :
      ∃ v : rootsOfUnity d k, Sp ρ (g.val.val a/a) v.val.val := by
    have h : Sp ρ ((g.val.val a/a)^d) 1 := by rw [he];exact Sp.one ρ
    obtain ⟨v,hv,s⟩ := unit_of_pow (q:=q) hd h one_ne_zero
    have hv' : v^d=1 := (power s d).unique h
    exact ⟨⟨Units.mk0 v hv,(mem_rootsOfUnity' ..).mpr hv'⟩,s⟩
  choose w hw using each
  have ho : w 1=1 := by
    apply Subtype.ext
    apply Units.ext
    have h1 := hw 1
    change Sp ρ (a/a) _ at h1
    rw [div_self hn] at h1
    exact h1.unique (Sp.one ρ)
  have hm (g r : inertiaOver χ ρ) : w (g*r)=w g*w r := by
    apply Subtype.ext
    apply Units.ext
    have h := (hw g).mul ((hw r).transfer (σ:=g.val.val) (RingHom.id k) g.property)
    have he' : g.val.val a/a*g.val.val (r.val.val a/a)=(g*r).val.val a/a := by
      change _=g.val.val (r.val.val a)/a
      rw [map_div₀]
      exact (by
        have h0 := (map_ne_zero_iff g.val.val g.val.val.injective).mpr hn
        field_simp)
    rw [he'] at h
    exact (hw _).unique h
  exact ⟨{ toFun := w, map_one' := ho, map_mul' := hm },hw⟩

theorem choose_universal (ρ : ZI →+* k) [IsAlgClosed k]
    (hp : 0<p) (hq : 2<q) (hb : p<q) (hχ : Cuts (-(p:ℚ)) χ)
    (hd : 0<d) (hcop : ¬q∣d) :
    ∃ σ : inertiaOver χ ρ, Universal q d σ := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero (d:k) := ⟨fun h => hcop ((CharP.cast_eq_zero_iff k q d).mp h)⟩
  have hcard := HasEnoughRootsOfUnity.natCard_rootsOfUnity k d
  obtain ⟨z,hz⟩ := radical q d hd
  let a := algebraMap ZI AA z
  have ha : a^d=(q:AA) := by unfold a;rw [←map_pow,hz,map_natCast]
  have h0 : a≠0 := by
    intro h
    rw [h,zero_pow hd.ne'] at ha
    exact (Nat.cast_ne_zero.mpr (Fact.out (p:=q.Prime)).ne_zero : (q:AA)≠0) ha.symm
  have hs : Slope ρ q d a := by
    refine ⟨1,one_ne_zero,?_⟩
    rw [ha,div_self (Nat.cast_ne_zero.mpr (Fact.out (p:=q.Prime)).ne_zero)]
    exact Sp.one _
  obtain ⟨ξ,hξ⟩ := residue_character hd ha χ ρ
  have honto : Function.Surjective ξ := by
    refine onto ξ hp hq hb hχ hd hcop hs ?_ hcard
    intro g r he
    apply (div_left_inj₀ h0).mp
    have hg := hξ g
    rw [he] at hg
    apply separate hcop hg (hξ r) (ξ r).val.ne_zero
    rw [div_pow,div_pow,←map_pow g.val.val a d,←map_pow r.val.val a d,ha,map_natCast,map_natCast]
  obtain ⟨v,hv⟩ := IsCyclic.exists_generator (α:=rootsOfUnity d k)
  obtain ⟨σ,rfl⟩ := honto v
  refine ⟨σ,?_⟩
  intro T inst ψ hc s hsl hi
  let _ : Finite T := Nat.finite_of_card_ne_zero (by rw [hc];exact hd.ne')
  have hid (g r : inertiaOver χ ρ) (he : ψ g=ψ r) : g.val.val s=r.val.val s := by
    have hy := hi (r⁻¹*g) (by rw [map_mul,map_inv,he,inv_mul_cancel])
    apply r.val.val.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    exact hy
  refine lifts_generator ψ ξ (onto ψ hp hq hb hχ hd hcop hsl hid hc)
    honto (hc.trans hcard.symm) ?_ hv
  intro g r he
  have he' := separates hd hcop hz hsl (g:=g.val.val) (r:=r.val.val)
    g.property r.property (hid _ _ he)
  have ha' : g.val.val a=r.val.val a := congrArg (algebraMap ZI AA) he'
  have hg := hξ g
  rw [ha'] at hg
  exact Subtype.ext (Units.ext (hg.unique (hξ r)))

end DotsCurve.TameLine
#print axioms DotsCurve.TameLine.lifts_generator
#print axioms DotsCurve.TameLine.residue_character
#print axioms DotsCurve.TameLine.choose_universal

/-! CP281. The same selected inertia generator gives the exact trace
on each old CM lattice, for any initial child. The input on the
Hecke side is the sum over actual additive-index-q neighbours, not
a Galois orbit or any hypothesized dynamical trace. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Cartan
open G5.AstraFrob G5.AstraTate AstraSelmer TameLine _root_.DotsCurve.Derivative TateImage Good Inert
open scoped Classical
variable {N p q : ℕ} {f : Form p N} {χ : Quad ℚ} {k : Type} [Field k]
    {ρ : ZI →+* k} {M : Type*} [AddCommGroup M] {A : Type} [CommRing A]
    {I : AddSubgroup A} {m : ℚ} {σ : inertiaOver χ ρ}
    [Fact q.Prime] [NoRoot f q]

@[instance_reducible] def locations {e : OrderMap A f q} (h : e.Fresh I) : Fintype (Index I q) :=
  let _ : Finite (Torus f q) := Nat.finite_of_card_ne_zero (by rw [card];omega)
  let _ : Fintype (Torus f q) := Fintype.ofFinite _
  Fintype.ofEquiv _ (e.orbit h)


variable {e : OrderMap A f q} {L : Line f q M χ ρ} {Z : Index I q → Geom m}

def Covariant (L : Line f q M χ ρ) (e : OrderMap A f q) (Z : Index I q → Geom m) : Prop :=
  ∀ g : inertiaOver χ ρ, ∀ i j,
    (L.row e i).map (L.action g)=L.row e j → move m g.val (Z i)=Z j

def HasSlope (L : Line f q M χ ρ) : Prop :=
  ∃ s : AA, Slope ρ q (q+1) s ∧
    ∀ g : inertiaOver χ ρ, (∃ n : ℕ, L.action g (L.basis 1)=n • L.basis 1) →
      g.val.val s=s

theorem powers (h : e.Fresh I) (hg : Covariant L e Z)
    (g : inertiaOver χ ρ) (j : ℕ) (t : Torus f q) :
    move m (g.val^j) (Z (e.orbit h t))=Z (e.orbit h (L.project g^j*t)) := by
  rw [←Subgroup.coe_pow,←map_pow]
  exact hg _ _ _ (L.row_image h _ t)

theorem serves (hσ : Universal q (q+1) σ) (hs : HasSlope L) :
    ∀ t, t ∈ Subgroup.zpowers (L.project σ) := by
  obtain ⟨s,hsl,hi⟩ := hs
  exact hσ _ card hsl (fun g h => hi g (L.fixed_line g h))

theorem simultaneous [Fintype (Index I q)] (h : e.Fresh I) (hg : Covariant L e Z)
    (hσ : Universal q (q+1) σ) (hs : HasSlope L) (i : Index I q) :
    move m (σ.val^(q+1)) (Z i)=Z i ∧
    orbitTrace σ.val (q+1) (Z i)=∑ j, Z j := by
  obtain ⟨t,rfl⟩ := (e.orbit h).surjective i
  have hgen := serves hσ hs
  constructor
  · rw [powers h hg,period hgen]
    exact congrArg (fun u => Z (e.orbit h u)) (one_mul t)
  let r := (e.orbit h).symm.trans ((Equiv.mulRight t).trans (e.orbit h))
  calc
    _ = ∑ j ∈ Finset.range (q+1), (Z ∘ r) (e.orbit h (L.project σ^j)) := by
      unfold orbitTrace
      apply Finset.sum_congr rfl
      intro j _
      rw [powers h hg]
      simp only [Function.comp_apply,r,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.coe_mulRight]
    _ = ∑ j, Z j := by
      rw [full_sum e h hgen]
      exact Equiv.sum_comp r Z

theorem all_residues [CharP k q] {γ : Γ ℚ} {r : Geom m →+ Good.fiber m q k}
    (red : Reduction m q ρ γ r) (h : e.Fresh I) (hg : Covariant L e Z)
    (ho : Function.Surjective L.project) (i : Index I q) (hi : AbelianAt χ (Z i))
    (t : cutGroup χ) (j : Index I q) :
    r (move m t (Z j))=r (move m t (Z i)) := by
  obtain ⟨u,rfl⟩ := (e.orbit h).surjective i
  obtain ⟨v,rfl⟩ := (e.orbit h).surjective j
  obtain ⟨g,hg'⟩ := ho (v*u⁻¹)
  have he := hg g _ _ (L.row_image h g u)
  rw [hg',inv_mul_cancel_right] at he
  rw [←he,hi.commute]
  exact red.inertia _ g.property _

end DotsCurve.Center.Receiver.CM.Cartan
#print axioms DotsCurve.Center.Receiver.CM.Cartan.simultaneous
#print axioms DotsCurve.Center.Receiver.CM.Cartan.all_residues
