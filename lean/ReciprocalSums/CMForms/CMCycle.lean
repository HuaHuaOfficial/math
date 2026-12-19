import ReciprocalSums.CMForms.CMAlpha

/-! A single tame generator cycles the q+1 genuine cyclic subgroups in
every eligible marked CM chart. We do not posit a torus-centralization
law or identify a Galois element by an arbitrary index permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
namespace ReciprocalSums.EllipticCurves.TameLine
open ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Center Good ReciprocalSums.EllipticCurves.CM
open scoped Classical
variable {k : Type} [Field k] {ρ : ZI →+* k} {q d : ℕ} {χ : Quad ℚ}
  [Fact q.Prime] [CharP k q] [IsAlgClosed k] {σ : inertiaOver χ ρ}

/-- The chosen generator works even for a pointed set, without first
making its q+1 labels themselves a group. -/
theorem Universal.cycle {T : Type} (hσ : Universal q d σ)
    (hd : 0<d) (hcop : ¬q∣d) {s : AA} (hs : Slope ρ q d s)
    (ψ : inertiaOver χ ρ → T) (hc : Nat.card T=d)
    (hid : ∀ g r, ψ g=ψ r → g.val.val s=r.val.val s) :
    Function.Bijective (fun i : Fin d => ψ (σ^i.val)) ∧
      ∀ g : inertiaOver χ ρ, ψ (g * σ^d) = ψ g := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero (d:k) := ⟨fun h => hcop ((CharP.cast_eq_zero_iff k q d).mp h)⟩
  let _ : Finite T := Nat.finite_of_card_ne_zero (by rw [hc];exact hd.ne')
  have hcard := HasEnoughRootsOfUnity.natCard_rootsOfUnity k d
  obtain ⟨z,hz⟩ := radical q d hd
  let a := algebraMap ZI AA z
  have ha : a^d=(q:AA) := by unfold a;rw [←map_pow,hz,map_natCast]
  have h0 : a≠0 := by
    intro h
    rw [h,zero_pow hd.ne'] at ha
    exact (Nat.cast_ne_zero.mpr (Fact.out (p:=q.Prime)).ne_zero : (q:AA)≠0) ha.symm
  have hsl : Slope ρ q d a := by
    refine ⟨1,one_ne_zero,?_⟩
    rw [ha,div_self (Nat.cast_ne_zero.mpr (Fact.out (p:=q.Prime)).ne_zero)]
    exact Sp.one _
  obtain ⟨ξ,hξ⟩ := residue_character hd ha χ ρ
  have hgen : ∀ t, t ∈ Subgroup.zpowers (ξ σ) := by
    apply hσ ξ hcard hsl
    intro g he
    have hg := hξ g
    rw [he] at hg
    have ha' : g.val.val a/a=1 := by
      apply separate hcop hg (Sp.one ρ) one_ne_zero
      rw [div_pow,←map_pow g.val.val a d,ha,map_natCast,one_pow,
        div_self (Nat.cast_ne_zero.mpr (Fact.out (p:=q.Prime)).ne_zero)]
    exact (div_eq_one_iff_eq h0).mp ha'
  have hh (g r : inertiaOver χ ρ) (he : ψ g=ψ r) : ξ g=ξ r := by
    have he' := separates hd hcop hz hs (g:=g.val.val) (r:=r.val.val)
      g.property r.property (hid _ _ he)
    have ha' : g.val.val a=r.val.val a := congrArg (algebraMap ZI AA) he'
    have hg := hξ g
    rw [ha'] at hg
    exact Subtype.ext (Units.ext (hg.unique (hξ r)))
  have ho : orderOf (ξ σ)=d := (orderOf_eq_card_of_forall_mem_zpowers hgen).trans hcard
  have hin (i j : Fin d) (he : ξ (σ^i.val)=ξ (σ^j.val)) : i=j := by
    rw [map_pow,map_pow] at he
    exact Fin.ext (pow_injOn_Iio_orderOf
      (show i.val < orderOf (ξ σ) by rw [ho];exact i.isLt)
      (show j.val < orderOf (ξ σ) by rw [ho];exact j.isLt) he)
  have bij : Function.Bijective (fun i : Fin d => ψ (σ^i.val)) :=
    (Nat.bijective_iff_injective_and_card _).mpr
      ⟨fun i j he => hin i j (hh _ _ he), by rw [Nat.card_fin,hc]⟩
  refine ⟨bij,?_⟩
  intro g
  obtain ⟨i,hi⟩ := bij.2 (ψ (g*σ^d))
  obtain ⟨j,hj⟩ := bij.2 (ψ g)
  have hpwr : (ξ σ)^d=1 := by simpa only [ho] using pow_orderOf_eq_one (ξ σ)
  have hξij : ξ (σ^i.val)=ξ (σ^j.val) := by
    rw [hh (σ^i.val) _ hi,hh (σ^j.val) _ hj,map_mul,map_pow,hpwr,mul_one]
  have hij := hin i j hξij
  subst j
  exact hi.symm.trans hj

end ReciprocalSums.EllipticCurves.TameLine

namespace ReciprocalSums.ComplexMultiplication.Analytic
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TameLine
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.Diophantine.Division
open scoped Classical
variable {k : Type} [Field k] {ρ : ZI →+* k} {q : ℕ} {χ : Quad ℚ}
  [Fact q.Prime] [CharP k q] [IsAlgClosed k] {σ : inertiaOver χ ρ}
variable {L : PeriodPair} {a b : ℂ} {ι : AA →+* ℂ}

def direction (v : Plane q) : Option (ZMod q) :=
  if v.2=0 then none else some (v.1/v.2)

def ray (q : ℕ) (i : Option (ZMod q)) : ZMod q →+ Plane q :=
  match i with
  | none => (AddMonoidHom.id _).prod 0
  | some d => (AddMonoidHom.mulLeft d).prod (AddMonoidHom.id _)

theorem direction_scale {v : Plane q} (h : v≠0) :
    ∃ u : (ZMod q)ˣ, v=(u:ZMod q).val • ray q (direction v) 1 := by
  obtain ⟨x,y⟩ := v
  by_cases hy : y=0
  · subst y
    have hx : x≠0 := fun e => h (by rw [e];rfl)
    refine ⟨Units.mk0 x hx,?_⟩
    ext <;> simp [direction,ray,nsmul_eq_mul]
  refine ⟨Units.mk0 y hy,?_⟩
  ext <;> simp [direction,ray,hy,nsmul_eq_mul]
  field_simp

theorem common {v w : Plane q} (hv : v≠0) (hw : w≠0) (h : direction v=direction w) :
    ∃ u : (ZMod q)ˣ, v=(u:ZMod q).val • w := by
  obtain ⟨a,ha⟩ := direction_scale hv
  obtain ⟨b,hb⟩ := direction_scale hw
  refine ⟨a/b,?_⟩
  rw [h] at ha
  refine ha.trans ?_
  conv_rhs => rw [hb]
  ext <;> simp [nsmul_eq_mul,←mul_assoc]

namespace Frame
variable (A : Frame ι L a b)
theorem complete (hq : 2<q) (P : Points A.μ) (ht : q • P=0) :
    ∃ u : Plane q, A.entry q u=P := by
  let e := Fintype.equivFinOfCardEq
    (show Fintype.card (Plane q)=q^2 by rw [Fintype.card_prod,ZMod.card,pow_two])
  obtain ⟨i,he⟩ := ReciprocalSums.Diophantine.Division.exhausted hq ((A.entry q) ∘ e.symm)
    ((A.independent q).comp e.symm.injective) (fun _ => A.torsion _) ht
  exact ⟨e.symm i,he⟩

theorem xc_agrees {m : AA} {g : GI} (h : g m=m) (P : Points m) :
    g (xc P)=xc (pointHom g.toRingHom (m:=m) (n:=m) h P) := by
  cases P with
  | zero => exact map_one g
  | some => rfl

theorem cycle_aux (hq : 2<q) (hσ : Universal q (q+1) σ)
    (hm : ∀ g : inertiaOver χ ρ, g.val.val A.μ=A.μ) {P : Points A.μ}
    (hp : P≠0) (ht : q • P=0) (hf : RealSlope.Fixed ρ q P) :
    let G := fun g : inertiaOver χ ρ =>
      pointHom g.val.val.toRingHom (m:=A.μ) (n:=A.μ) (hm g)
    (∃ e : Fin (q+1) ≃ Option (ZMod q),
      ∀ i : Fin (q+1), ∃ u : (ZMod q)ˣ, G (σ^i.val) P=A.entry q (ray q (e i) u)) ∧
    (∃ u : (ZMod q)ˣ, G (σ^(q+1)) P=(u:ZMod q).val • P) := by
  let G := fun g : inertiaOver χ ρ => pointHom g.val.val.toRingHom
    (m:=A.μ) (n:=A.μ) (hm g)
  have hg (g : inertiaOver χ ρ) : G g P≠0 := by
    intro he
    exact hp (onPoints_injective g.val.val.toRingHom (hm g)
      (he.trans (map_zero (G g)).symm))
  choose z hz using fun g : inertiaOver χ ρ =>
    A.complete hq (G g P) (by rw [←map_nsmul,ht,map_zero])
  have hn (g) : z g ≠ 0 := fun h => hg g ((hz g).symm.trans (by rw [h,map_zero]))
  obtain ⟨s,hs,hi⟩ := hf
  let ψ := fun g => direction (z g)
  have lift (g r) (he : ψ g=ψ r) :
      ∃ u : (ZMod q)ˣ, G g P=(u:ZMod q).val • G r P := by
    obtain ⟨u,hu⟩ := common (hn g) (hn r) he
    refine ⟨u,?_⟩
    rw [←hz,←hz,hu,map_nsmul]
  have hid (g r) (he : ψ g=ψ r) : g.val.val s=r.val.val s := by
    obtain ⟨u,hu⟩ := lift g r he
    apply r.val.val.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    refine hi (r.val.val⁻¹ * g.val.val) ⟨(u:ZMod q).val,?_⟩
    intro i _
    apply r.val.val.injective
    change r.val.val (r.val.val.symm (g.val.val (xc (i • P))))=_
    rw [AlgEquiv.apply_symm_apply,xc_agrees (hm g),xc_agrees (hm r)]
    change xc (G g (i • P))=xc (G r (i • ((u:ZMod q).val • P)))
    rw [map_nsmul,map_nsmul,map_nsmul,hu]
  have hc : Nat.card (Option (ZMod q))=q+1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,ZMod.card]
  have hcop : ¬q∣q+1 := fun he =>
    (show ¬q∣1 from fun h1 => (show 1<q by omega).not_ge (Nat.le_of_dvd Nat.one_pos h1))
      ((Nat.dvd_add_right (dvd_refl q)).mp he)
  obtain ⟨bij,back⟩ := hσ.cycle (Nat.succ_pos q) hcop hs ψ hc hid
  constructor
  · refine ⟨Equiv.ofBijective _ bij,?_⟩
    intro i
    let g := σ^i.val
    obtain ⟨u,hu⟩ := direction_scale (hn g)
    refine ⟨u,?_⟩
    change G g P=A.entry q (ray q (direction (z g)) ↑u)
    rw [←hz g]
    apply congrArg (A.entry q)
    exact hu.trans (by rw [←map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val])
  · have hone : G 1 P=P := by cases P <;> rfl
    obtain ⟨u,hu⟩ := lift (σ^(q+1)) 1 (by simpa only [one_mul] using back 1)
    rw [hone] at hu
    exact ⟨u,hu⟩

theorem cycles (hq : 2<q) (hσ : Universal q (q+1) σ)
    (hm : ∀ g : inertiaOver χ ρ, g.val.val A.μ=A.μ)
    (hb : Clean ρ A.μ) {p u c n d : ℕ} {ω : ℂ} (he : d^2+p=4*u*c)
    (hw : ω^2+(d:ℂ)*ω+(u:ℂ)*c=0)
    (hwL : ∀ z∈L.lattice, (n:ℂ)*ω*z∈L.lattice)
    (hi : ¬IsSquare (-(p:ZMod q))) (hn : ¬q∣n)
    (P : Points A.μ) (hp : P≠0) (ht : q • P=0) :
    let G := fun g : inertiaOver χ ρ =>
      pointHom g.val.val.toRingHom (m:=A.μ) (n:=A.μ) (hm g)
    (∃ e : Fin (q+1) ≃ Option (ZMod q),
      ∀ i : Fin (q+1), ∃ u : (ZMod q)ˣ, G (σ^i.val) P=A.entry q (ray q (e i) u)) ∧
    (∃ u : (ZMod q)ˣ, G (σ^(q+1)) P=(u:ZMod q).val • P) :=
  A.cycle_aux hq hσ hm hp ht (A.fixed_slope hq hb he hw hwL hi hn P hp ht)

end Frame
end ReciprocalSums.ComplexMultiplication.Analytic
