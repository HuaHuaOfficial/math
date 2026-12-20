import ReciprocalSums.CMForms.CMUnits

/-! A genuine period self-correspondence on the q-grid. The ring endomorphism
and the unit ratio are constructed, not taken as local hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.Good ReciprocalSums.Selmer ReciprocalSums.Frobenius
open ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.Diophantine.Division PeriodPair
open scoped Classical

variable {L M : PeriodPair} {a b α : ℂ} {ι : AA →+* ℂ} {q N : ℕ}

theorem finite_cover (A : Frame ι L a b) (hL : L.lattice ≤ M.lattice) (hn : 0<N)
    (hk : ∀ u : M.lattice, N • (u:ℂ) ∈ L.lattice) :
    ∃ (J : Type) (_ : AddCommGroup J), Finite J ∧ (∀ i : J, N • i=0) ∧
      Nonempty (Cover L M J) := by
  let : NeZero N := ⟨hn.ne'⟩
  let lift : M.lattice →+ grid L :=
    { toFun := fun u => ⟨u,N,hn,hk u⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let F := (A.D.table ι A.eq).comp lift
  have fin : Set.Finite (F.range : Set (Points A.μ)) := by
    apply (Set.finite_range (A.entry N)).subset
    rintro _ ⟨u,rfl⟩
    exact A.enumerate (lift u) (hk u)
  choose r hr using fun i : F.range => (show ∃ u : M.lattice, F u=(i:Points A.μ) from i.2)
  let R : F.range → M.lattice := fun i => if i=0 then 0 else r i
  have H (i : F.range) : F (R i)=(i:Points A.μ) := by
    by_cases hi : i=0
    · simp [hi,R]
    · simpa only [R,ite_eq_right hi] using hr i
  refine ⟨F.range, inferInstance, fin.to_subtype, ?_,⟨{
    rep := fun j => R j
    zero := by simp [R]
    le := hL
    mem := fun i => (R i).property
    add := ?_
    sep := ?_
    all := ?_ }⟩⟩
  · intro i
    apply Subtype.ext
    change N • (i:Points A.μ)=0
    rw [←H i]
    exact (A.D.order ι A.eq (lift (R i)) N).mpr (hk _)
  · intro i j
    apply (A.D.residue ι A.eq (lift (R i+R j)) (lift (R (i+j)))).mp
    change F (R i+R j) = F (R (i+j))
    rw [map_add,H,H,H]
    rfl
  · intro i he
    apply Subtype.ext
    change (i:Points A.μ)=0
    rw [←H i]
    exact (A.D.zero ι A.eq (lift (R i))).mpr he
  · intro z hz
    let u : M.lattice := ⟨z,hz⟩
    let j : F.range := ⟨F u,u,rfl⟩
    exact ⟨j,(A.D.residue ι A.eq (lift u) (lift (R j))).mp (H j).symm⟩

def pull (L : PeriodPair) (α : ℂ) (ha : α≠0) : PeriodPair where
  ω₁ := L.ω₁/α
  ω₂ := L.ω₂/α
  indep := by
    have hi := L.indep
    rw [linearIndependent_fin2] at hi ⊢
    refine ⟨div_ne_zero hi.1 ha,fun r h => hi.2 r ?_⟩
    change r • (L.ω₂/α)=L.ω₁/α at h
    change r • L.ω₂=L.ω₁
    rw [Complex.real_smul,←mul_div_assoc] at h
    rw [Complex.real_smul]
    exact (div_left_inj₀ ha).mp h

theorem pull_iff (L : PeriodPair) (ha : α≠0) (u : ℂ) :
    α*u∈L.lattice ↔ u∈(pull L α ha).lattice := by
  rw [PeriodPair.mem_lattice,PeriodPair.mem_lattice]
  refine exists_congr (fun r => exists_congr (fun s => ?_))
  dsimp [pull]
  rw [←mul_div_assoc,←mul_div_assoc,←add_div,div_eq_iff ha,mul_comm α]


namespace Frame
variable (hα : ∀ z∈L.lattice, α*z∈L.lattice)

def scale : L.lattice →+ L.lattice where
  toFun u := ⟨α*u,hα _ u.2⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_add' _ _ := Subtype.ext (mul_add _ _ _)

theorem scale_label {u v : L.lattice} (he : label L q u=label L q v) :
    label L q (scale hα u) = label L q (scale hα v) := by
  rw [←sub_eq_zero,←map_sub,labelled_zero] at he
  obtain ⟨t,ht⟩ := he
  rw [←sub_eq_zero,←map_sub,←map_sub,labelled_zero]
  exact ⟨scale hα t,by rw [←map_nsmul,ht]⟩

variable [NeZero q]

def action (q : ℕ) [NeZero q] : Plane q →+ Plane q where
  toFun v := label L q (scale hα (pick L q v))
  map_zero' := by
    have hh : label L q (pick L q 0)=label L q 0 := by rw [labelled,map_zero]
    simpa only [map_zero] using scale_label hα hh
  map_add' u v := by
    rw [←map_add,←map_add]
    apply scale_label
    rw [map_add,labelled,labelled,labelled]

theorem action_on (u : L.lattice) :
    action hα q (label L q u) = label L q (scale hα u) :=
  scale_label hα (labelled _)

theorem quadratic (d h : ℤ) (he : α^2=(d:ℂ)+h*α) (x : Plane q) :
    action hα q (action hα q x) = d • x+h • action hα q x := by
  obtain ⟨u,rfl⟩ : ∃ u : L.lattice, label L q u = x := ⟨_,labelled x⟩
  rw [action_on,action_on,←map_zsmul,←map_zsmul,←map_add]
  refine congrArg (label L q) (Subtype.ext ?_)
  change α*(α*(u:ℂ)) = d • (u:ℂ) + h • (α*(u:ℂ))
  rw [zsmul_eq_mul,zsmul_eq_mul]
  linear_combination (u:ℂ)*he

theorem action_entry (A : Frame ι L a b) (u : L.lattice) :
    A.entry q (label L q u)= A.D.table ι A.eq (divide L q u) :=
  (A.equal _ _).mpr (labelled _)

end Frame

namespace Frame
variable {k : Type} [Field k] {ρ : ZI →+* k} [Fact q.Prime] [CharP k q]
variable (A : Frame ι L a b)

theorem scaled_x (ha : α≠0) (hm : ∀ z : ℂ, α*z∈L.lattice ↔ z∈M.lattice)
    (h₁ : α*a-a∈L.lattice) (h₂ : α*b-b∈L.lattice) (z : ℂ) :
    WP.x M a b z = WP.x L a b (α*z) := by
  unfold WP.x
  rw [←WP.similarP ha hm z,←WP.similarP ha hm a,←WP.similarP ha hm b,
    WP.eq_of_period L h₁, WP.eq_of_period L h₂, ←mul_sub,←mul_sub,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

theorem proportion (hq : 2<q) (hb : Clean ρ A.μ)
    (ho : Odd N) (hn : ¬q∣N) (h : ℤ) (he : α^2= -(N:ℂ)+h*α)
    (hα : ∀ z ∈ L.lattice, α*z ∈ L.lattice)
    (ha : α*a-a∈L.lattice) (hc : α*b-b∈L.lattice)
    (r : Plane q) (hp : A.entry q r≠0) (hp' : A.entry q (action hα q r)≠0)
    (hx : xc (A.entry q r)≠0) (hx' : Sp ρ (xc (A.entry q r))⁻¹ 0) :
    UnitAt ρ (xc (A.entry q r) / xc (A.entry q (action hα q r))) := by
  have ha₀ : α≠0 := by
    intro hzero
    have hh : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr ho.pos.ne'
    simp [hzero,hh] at he
  let M := pull L α ha₀
  have hm : ∀ z : ℂ, α*z ∈ L.lattice ↔ z∈M.lattice := pull_iff L ha₀
  have hL : L.lattice ≤ M.lattice := fun z hz => (hm z).mp (hα z hz)
  have hN (u : M.lattice) : N • (u:ℂ)∈L.lattice := by
    have ht := (hm _).mpr u.2
    have hh : N • (u:ℂ) = h • (α*(u:ℂ))-α*(α*(u:ℂ)) := by
      rw [nsmul_eq_mul,zsmul_eq_mul]
      linear_combination (u:ℂ)*he
    rw [hh]
    exact L.lattice.sub_mem (L.lattice.smul_mem h ht) (hα _ ht)
  obtain ⟨J,inst,fin,hJ,⟨C⟩⟩ := finite_cover A hL ho.pos hN
  let := Fintype.ofFinite J
  have ha' : a∉M.lattice :=
    fun h => A.D.ha (by simpa only [sub_sub_cancel] using L.lattice.sub_mem ((hm a).mpr h) ha)
  have hb' : b∉M.lattice :=
    fun h => A.D.hb (by simpa only [sub_sub_cancel] using L.lattice.sub_mem ((hm b).mpr h) hc)
  have hd' : ℘[M] b≠℘[M] a := by
    rw [←WP.similarP ha₀ hm b,←WP.similarP ha₀ hm a,WP.eq_of_period L ha,WP.eq_of_period L hc]
    exact fun e => A.D.hd (mul_left_cancel₀ (pow_ne_zero 2 ha₀) e)
  obtain ⟨HM⟩ := Mark.exists_of_periods ha' hb' (hL A.D.ta) (hL A.D.tb) hd'
  let v := fun j => xc (C.kernel A.D ι A.eq ho.pos hJ j)
  have hv (j : J) (hj : j≠0) : ι (v j)=WP.x L a b (C.rep j) :=
    C.kernel_coordinate A.D hJ ι A.eq ho.pos j hj
  have hs := C.kernel_units A ho hJ hq hb hn
  have e : push A.μ (xc (A.entry q r)) v = xc (A.entry q (action hα q r)) := by
    obtain ⟨u,rfl⟩ : ∃ u : L.lattice, label L q u=r := ⟨_,labelled _⟩
    rw [action_on,action_entry] at hp'
    rw [action_on,action_entry,action_entry]
    rw [action_entry] at hp
    have hz := mt (A.D.zero ι A.eq (divide L q u)).mpr hp
    have hz' := mt (A.D.zero ι A.eq (divide L q (scale hα u))).mpr hp'
    have hf : ((divide L q (scale hα u)):ℂ)=α*(divide L q u:ℂ) :=
      mul_div_assoc α (u:ℂ) q
    rw [hf] at hz'
    have hout : (divide L q u:ℂ)∉M.lattice := fun h => hz' ((hm _).mpr h)
    apply ι.injective
    unfold xc
    rw [(C.linked A.D ho hJ ι A.eq hv HM hout (A.D.abscissa ι A.eq _ hz)).2,
      scaled_x ha₀ hm ha hc]
    have he' := A.D.abscissa ι A.eq (divide L q (scale hα u)) (by rw [hf];exact hz')
    rw [hf] at he'
    exact he'.symm
  rw [←e]
  exact comparison hs hb hx hx'

variable [IsAlgClosed k]
theorem fixed_slope (hq : 2<q) (hb : Clean ρ A.μ)
    {p u c n d : ℕ} {ω : ℂ} (he : d^2+p=4*u*c)
    (hw : ω^2+(d:ℂ)*ω+(u:ℂ)*c=0)
    (hwL : ∀ z∈L.lattice, (n:ℂ)*ω*z∈L.lattice)
    (hi : ¬IsSquare (-(p:ZMod q))) (hn : ¬q∣n) :
    ∀ P : Points A.μ, P≠0 → q • P=0 → RealSlope.Fixed ρ q P := by
  let v := 1+2*(n:ℂ)*ω
  have hv (z) (hz : z∈L.lattice) : v*z∈L.lattice := by
    have he : v*z=z+(n:ℂ)*ω*(z+z) := by unfold v;ring
    rw [he]
    exact L.lattice.add_mem hz (hwL _ (L.lattice.add_mem hz hz))
  have hm (z : ℂ) (hz : z+z∈L.lattice) : v*z-z∈L.lattice := by
    rw [show v*z-z=(n:ℂ)*ω*(z+z) by unfold v;ring]
    exact hwL _ hz
  have he' : v^2 = -(degree p d n:ℂ)+(↑(2*(1-(n:ℤ)*d):ℤ):ℂ)*v := by
    simpa [v] using alpha_relation he hw n
  have hq₂ : Fintype.card (Plane q)=q^2 := by
    rw [Fintype.card_prod,ZMod.card,pow_two]
  refine RealSlope.marked (b:=d) hq hb hi hn hq₂ (A.entry q) (A.independent q)
    A.torsion (action hv q) ?_ (A.proportion hq hb (degree_odd he n)
      (degree_avoids hi d n) _ he' hv (hm _ A.D.ta) (hm _ A.D.tb))
  exact quadratic hv _ _ (by push_cast; simpa using he')
end Frame
end ReciprocalSums.ComplexMultiplication.Analytic
