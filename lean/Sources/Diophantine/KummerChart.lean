import ReceiverCMTables

/-! Red39. An honest common analytic chart for both members of an
arbitrary finite cyclic lattice cover. We extract a primitive target
vector; the given generator is a multiple of it, not presumed primitive.
No simultaneous basis is part of the input, even at composite levels. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Velu
open PeriodPair DotsCM.Norm G5.AstraFrob UpperHalfPlane
open scoped Classical
variable {L M : PeriodPair} {N : ℕ}

private theorem span_pair {u v : ℂ} (hu : u∈M.lattice) (hv : v∈M.lattice)
    (r s : ℤ) : (r:ℂ)*u+s*v∈M.lattice := by
  rw [←zsmul_eq_mul,←zsmul_eq_mul]
  exact M.lattice.add_mem (M.lattice.smul_mem _ hu) (M.lattice.smul_mem _ hv)

private theorem primitive_basis {t : ℂ} (ht : t∈M.lattice) (hne : t≠0) :
    ∃ (g : ℤ) (u v : ℂ), t=(g:ℂ)*u ∧ u∈M.lattice ∧ v∈M.lattice ∧
      ∀ z∈M.lattice, ∃ i j : ℤ, z=(i:ℂ)*v+j*u := by
  obtain ⟨a,b,hab⟩ := mem_lattice.mp ht
  have hg : 0 < Int.gcd a b := by
    apply Nat.pos_of_ne_zero
    intro h
    have ha := Int.gcd_dvd_left a b
    have hb := Int.gcd_dvd_right a b
    rw [h,Nat.cast_zero,zero_dvd_iff] at ha hb
    exact hne (by rw [←hab,ha,hb];simp)
  obtain ⟨x,y,hxy,hx,hy⟩ := Int.exists_gcd_one hg
  let g : ℤ := Int.gcd a b
  let r := Int.gcdA x y
  let s := Int.gcdB x y
  have hbez : (x:ℂ)*r+(y:ℂ)*s=1 := by
    have he : x*r+y*s=(1:ℤ) := (Int.gcd_eq_gcd_ab x y).symm.trans
      (by rw [hxy,Nat.cast_one])
    exact_mod_cast he
  let u : ℂ := (x:ℂ)*M.ω₁+y*M.ω₂
  let v : ℂ := -(s:ℂ)*M.ω₁+r*M.ω₂
  refine ⟨g,u,v,?_,mem_lattice.mpr ⟨x,y,rfl⟩,
    mem_lattice.mpr ⟨-s,r,by rw [Int.cast_neg]⟩,?_⟩
  · change a=x*g at hx
    change b=y*g at hy
    rw [←hab,hx,hy]
    unfold u
    push_cast
    ring
  · intro z hz
    obtain ⟨i,j,hij⟩ := mem_lattice.mp hz
    refine ⟨x*j-y*i,r*i+s*j,?_⟩
    calc
      z = 1*((i:ℂ)*M.ω₁+j*M.ω₂) := by rw [hij,one_mul]
      _ = _ := by
        rw [←hbez]
        unfold u v
        push_cast
        ring

/-- This is the relation for the representative *modulo* the lower
lattice, not additivity of the chosen set-theoretic representatives. -/
private theorem rep_mul (C : Cover L M (ZMod N)) (k : ℤ) :
    (k:ℂ)*C.rep 1-C.rep (k:ZMod N) ∈ L.lattice := by
  let F := QuotientAddGroup.mk' L.lattice.toAddSubgroup
  have hF (z : ℂ) : F z=0 ↔ z∈L.lattice := QuotientAddGroup.eq_zero_iff (N:=L.lattice.toAddSubgroup) z
  let G : ZMod N →+ ℂ ⧸ L.lattice.toAddSubgroup := {
    toFun j := F (C.rep j)
    map_zero' := by rw [C.zero,map_zero]
    map_add' := by
      intro i j
      have h := (hF _).mpr (C.add i j)
      rw [map_sub,map_add,sub_eq_zero] at h
      exact h.symm
  }
  apply (hF _).mp
  rw [map_sub,sub_eq_zero,←zsmul_eq_mul,map_zsmul]
  change k • G 1=G (k:ZMod N)
  rw [←map_zsmul,zsmul_eq_mul,mul_one]

private theorem period_to_zero (C : Cover L M (ZMod N)) {g : ℤ} {u : ℂ}
    (hg : C.rep 1=(g:ℂ)*u) (b : ℤ) (hb : (b:ℂ)*u∈L.lattice) :
    (b:ZMod N)=0 := by
  have hx : (b:ℂ)*C.rep 1∈L.lattice := by
    rw [hg,mul_left_comm,←zsmul_eq_mul]
    exact L.lattice.smul_mem g hb
  apply C.sep
  simpa only [sub_sub_cancel] using L.lattice.sub_mem hx (rep_mul C b)

private theorem adapted (C : Cover L M (ZMod N)) (hN : 1 < N) :
    ∃ (g : ℤ) (u v : ℂ), C.rep 1=(g:ℂ)*u ∧ IsUnit (g:ZMod N) ∧ u≠0 ∧
      (∀ t : ℂ, t∈M.lattice ↔ ∃ i j : ℤ, t=(i:ℂ)*v+j*u) ∧
      (∀ t : ℂ, t∈L.lattice ↔ ∃ i j : ℤ, t=(i:ℂ)*v+j*((N:ℂ)*u)) := by
  let _ : NeZero N := ⟨by omega⟩
  have hn : C.rep 1≠0 := fun he =>
    hN.ne (ZMod.one_eq_zero_iff.mp (C.sep 1 (by rw [he];exact L.lattice.zero_mem))).symm
  obtain ⟨g,u,v,hg,hu,hv,gen⟩ := primitive_basis (C.mem 1) hn
  have unit : IsUnit (g:ZMod N) := by
    obtain ⟨j,hj⟩ := C.all u hu
    let i : ℤ := j.val
    have hij : (i:ZMod N)=j := by simp [i]
    have hi := rep_mul C i
    rw [hij,hg] at hi
    have hx := L.lattice.sub_mem hi hj
    rw [sub_sub_sub_cancel_right,←mul_assoc,←Int.cast_mul] at hx
    have hm := period_to_zero C hg (i*g-1) (by
      rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul]
      exact hx)
    rw [Int.cast_sub,Int.cast_mul,Int.cast_one,sub_eq_zero,hij,mul_comm] at hm
    exact isUnit_iff_exists_inv.mpr ⟨j,hm⟩
  obtain ⟨j,hj⟩ := C.all v hv
  let k : ℤ := j.val
  have hkj : (k:ZMod N)=j := by simp [k]
  have h := rep_mul C k
  rw [hkj,hg] at h
  let d : ℤ := k*g
  let w := v-(d:ℂ)*u
  have hw : w∈L.lattice := by
    have ha := L.lattice.sub_mem hj h
    rw [sub_sub_sub_cancel_right,←mul_assoc,←Int.cast_mul] at ha
    exact ha
  have hm (t : ℂ) : t∈M.lattice ↔ ∃ i j : ℤ, t=(i:ℂ)*w+j*u := by
    constructor
    · intro ht
      obtain ⟨a,b,hab⟩ := gen t ht
      refine ⟨a,b+a*d,?_⟩
      rw [hab]
      unfold w
      push_cast
      ring
    · rintro ⟨i,l,rfl⟩
      exact span_pair (C.le hw) hu i l
  refine ⟨g,u,w,hg,unit,fun he => hn (by rw [hg,he,mul_zero]),hm,?_⟩
  intro t
  constructor
  · intro ht
    obtain ⟨a,b,hb⟩ := (hm t).mp (C.le ht)
    have hb' : (b:ℂ)*u∈L.lattice := by
      rw [hb] at ht
      have h' : (a:ℂ)*w∈L.lattice := by
        rw [←zsmul_eq_mul];exact L.lattice.smul_mem a hw
      have hz := L.lattice.sub_mem ht h'
      rw [show (a:ℂ)*w+b*u-a*w=(b:ℂ)*u by abel] at hz
      exact hz
    have hz := period_to_zero C hg b hb'
    obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b N).mp hz
    refine ⟨a,r,?_⟩
    rw [hb,hr]
    push_cast
    ring
  · rintro ⟨i,l,rfl⟩
    exact span_pair hw (by rw [←nsmul_eq_mul];exact mult_period C hu) i l


private theorem nonreal {v w:ℂ} (hw:w≠0)
    (h : ∀ t : ℂ, t∈L.lattice ↔ ∃ i j : ℤ, t=(i:ℂ)*v+j*w) : (v/w).im≠0 := by
  intro hi
  have e : ((v/w).re:ℂ)=v/w :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hi.symm)
  have ex (x:ℂ) (hx : x∈L.lattice) : ∃ a:ℝ, (a:ℂ)*w=x := by
    obtain ⟨i,j,hij⟩ := (h x).mp hx
    refine ⟨i*(v/w).re+j,?_⟩
    push_cast
    rw [e,hij]
    field_simp
  obtain ⟨r,hr⟩ := ex _ L.ω₁_mem_lattice
  obtain ⟨s,hs⟩ := ex _ L.ω₂_mem_lattice
  have z := (LinearIndependent.pair_iff.mp L.indep s (-r) (by
    rw [Complex.real_smul,Complex.real_smul,←hr,←hs,Complex.ofReal_neg]
    ring)).1
  apply one_ne_zero (α:=ℝ)
  exact (LinearIndependent.pair_iff.mp L.indep 0 1 (by
    rw [zero_smul,one_smul,zero_add,←hs,z,Complex.ofReal_zero,zero_mul])).2

/-- The generator is preserved up to a proved *unit* mod N. We only
orient the other vector; no change is made to either lattice. -/
theorem oriented_cover (C : Cover L M (ZMod N)) (hN : 1 < N) :
    ∃ (D : Chart L.lattice.toAddSubgroup) (g : ℤ),
      IsUnit (g:ZMod N) ∧ C.rep 1=(g:ℂ)*(D.w/(N:ℂ)) ∧
        ∀ t:ℂ, t∈M.lattice ↔ ∃ i j:ℤ, t=D.w*(i*(D.z:ℂ)+j/(N:ℂ)) := by
  obtain ⟨g,u,v,hg,hgu,hu,hM,hL⟩ := adapted C hN
  have hn : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  let w := (N:ℂ)*u
  have hw : w≠0 := mul_ne_zero hn hu
  have hx : ∃ s : ℤ, s*s=1 ∧ 0<((s:ℂ)*(v/w)).im := by
    rcases lt_or_gt_of_ne (nonreal hw hL) with h|h
    · exact ⟨-1,by decide,by simpa using h⟩
    · exact ⟨1,by decide,by simpa using h⟩
  obtain ⟨s,hs,hsr⟩ := hx
  let z : ℍ := ⟨(s:ℂ)*(v/w),hsr⟩
  have same (i:ℤ) : i*s*s=i := by rw [mul_assoc,hs,mul_one]
  have h₁ (i:ℤ) : w*((i:ℂ)*(z:ℂ))=((i*s:ℤ):ℂ)*v := by
    change w*((i:ℂ)*(s*(v/w)))=_
    rw [Int.cast_mul]
    field_simp
  have l (i j:ℤ) : w*((i:ℂ)*(z:ℂ)+j)=((i*s:ℤ):ℂ)*v+j*w := by
    rw [mul_add,h₁,mul_comm w]
  have r (i j:ℤ) : w*((i:ℂ)*(z:ℂ)+j/(N:ℂ))=((i*s:ℤ):ℂ)*v+j*u := by
    rw [mul_add,h₁]
    congr 1
    unfold w
    field_simp
  let D : Chart L.lattice.toAddSubgroup := {
    w := w
    z := z
    nw := hw
    mem := by
      intro t
      change t∈L.lattice ↔ ∃ a b:ℤ, t=w*(a*(z:ℂ)+b)
      rw [hL]
      constructor
      · rintro ⟨i,j,h⟩
        exact ⟨i*s,j,by rw [l,same,h]⟩
      · rintro ⟨i,j,h⟩
        exact ⟨i*s,j,by rw [l] at h;exact h⟩ }
  refine ⟨D,g,hgu,?_,?_⟩
  · change C.rep 1=(g:ℂ)*((N:ℂ)*u/N)
    rw [mul_div_cancel_left₀ _ hn,hg]
  · intro t
    change t∈M.lattice ↔ ∃ i j:ℤ, t=w*(i*(z:ℂ)+j/(N:ℂ))
    rw [hM]
    constructor
    · rintro ⟨i,j,h⟩
      exact ⟨i*s,j,by rw [r,same,h]⟩
    · rintro ⟨i,j,h⟩
      exact ⟨i*s,j,by rw [r] at h;exact h⟩

theorem oriented_chart {ιc : AA →+* ℂ} (T:Tables ιc N) (hN:1 < N) :
    ∃ C : Chart T.src.lattice.toAddSubgroup, ∀ t:ℂ, t∈T.tgt.lattice ↔
      ∃ a b:ℤ, t=C.w*(a*(C.z:ℂ)+b/(N:ℂ)) := by
  obtain ⟨D,_,_,_,h⟩ := oriented_cover T.cover hN
  exact ⟨D,h⟩

end DotsCurve.Center.Receiver.CM.Velu
#print axioms DotsCurve.Center.Receiver.CM.Velu.oriented_cover
#print axioms DotsCurve.Center.Receiver.CM.Velu.oriented_chart
