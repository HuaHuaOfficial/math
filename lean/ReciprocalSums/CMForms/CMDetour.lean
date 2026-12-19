import ReciprocalSums.CMForms.CMShield
import ReciprocalSums.KummerTheory.Remark
import Mathlib.RingTheory.Coprime.Lemmas

/-! An integral change of basis preserving the original
oriented level. Every non-backtracking two-step path corresponds to
z' ↦ p² z' in these bases. A returning path is a *single* old sheet,
not just a coincidence of j-values. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open UpperHalfPlane ReciprocalSums.ModularForms Filter CongruenceSubgroup
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM QSeries
open scoped Topology Classical MatrixGroups Manifold

variable {N a b d p:ℕ} {z w y:ℍ}

theorem Links.end_eq {X:Mat} (h:Links z w X) (h':Links z y X) (hne:X≠0) : w=y := by
  have hn : ((X 1 0:ℂ)*z+X 1 1)≠0 := by
    intro h₀
    exact hne (h.zero (independent z h₀).1 (independent z h₀).2)
  exact UpperHalfPlane.ext (mul_right_cancel₀ hn (h.symm.trans h'))

theorem rotate (hp:1<p^2) (hpd:a*d=p^2)
    (hc:(a*N).Coprime (d+b*N)) (hw:(a:ℂ)*z+b=(w:ℂ)*d) :
    ∃ γ δ:SL(2,ℤ),γ∈Gamma0 N ∧ δ∈Gamma0 N ∧ δ•w=mulN hp (γ•z) := by
  obtain ⟨A,D,hAD⟩ := hc.symm.isCoprime
  push_cast at hAD
  let γ : SL(2,ℤ) := ⟨!![A,-D;(a:ℤ)*N,d+(b:ℤ)*N],by
    rw [Matrix.det_fin_two]
    change A*(d+(b:ℤ)*N) - (-D)*(a*N)=1
    linear_combination hAD⟩
  let δ : SL(2,ℤ) := ⟨!![(d:ℤ)*A,-(a:ℤ)*D-b*A;N,1],by
    rw [Matrix.det_fin_two]
    change (d:ℤ)*A*1 - (-(a:ℤ)*D-b*A)*N=1
    linear_combination hAD⟩
  refine ⟨γ,δ,mem_level.mpr (dvd_mul_left (N:ℤ) a),mem_level.mpr (dvd_refl (N:ℤ)),?_⟩
  let X:Mat := !![(a:ℤ),b;0,d]
  let D₂:Mat := !![((p^2:ℕ):ℤ),0;0,1]
  have hx : Links z w X := by
    simp [X,Links,hw]
  have hy : Links (γ•z) (mulN hp (γ•z)) D₂ := by
    simp [D₂,Links,mulN]
  have hp' : ((p^2:ℕ):ℤ)=(a:ℤ)*d := by rw [←hpd,Nat.cast_mul]
  have hm : δ.val*X=D₂*γ.val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply,Fin.sum_univ_two,δ,γ,X,D₂,hp'] <;> simp <;> ring
  have h := hx.compose (modular δ w)
  rw [hm] at h
  apply h.end_eq ((modular γ z).compose hy)
  intro he
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_mul,γ.property,mul_one,Matrix.det_zero,Matrix.det_fin_two] at hdet
  have hp0 : p≠0 := by intro h;subst p;norm_num at hp
  simp [D₂,hp0] at hdet

theorem both_fixed (hN:1<N) {γ:SL(2,ℤ)} (hg:γ∈Gamma0 N) (z:ℍ) :
    bothJ hN (γ•z)=bothJ hN z := by
  change ![jv (γ•z),second hN (γ•z)] = ![jv z,second hN z]
  rw [jv_fixed γ z,fixed_second hN γ hg]

variable [Fact p.Prime]

def back : Option (Fin p) → Option (Fin p)
  | none => some ⟨0,(Fact.out:p.Prime).pos⟩
  | some _ => none

theorem return_eq (hN:1<N) (z:ℍ) (i:Option (Fin p)) :
    bothJ hN (newZ p (newZ p z i) (back i))=bothJ hN z := by
  have hp:(p:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  cases i with
  | none =>
    suffices h : newZ p (newZ p z none) (some ⟨0,(Fact.out:p.Prime).pos⟩)=z by rw [back,h]
    apply UpperHalfPlane.ext
    change ((p:ℂ)*z+(0:ℕ))/p=_
    simp [hp]
  | some i =>
    let γ:SL(2,ℤ) := ⟨!![1,(i.val:ℤ);0,1],by simp [Matrix.det_fin_two]⟩
    have h : newZ p (newZ p z (some i)) none=γ•z := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      change (p:ℂ)*(((z:ℂ)+i.val)/p)=_
      simp [γ]
      field_simp
    rw [back,h,both_fixed hN (γ:=γ) (mem_level.mpr (dvd_zero _))]

theorem across (hp:1<p^2) (hn:¬p∣N) (z:ℍ) (i j:Option (Fin p)) (hne:j≠back i) :
    ∃ γ δ:SL(2,ℤ),γ∈Gamma0 N ∧ δ∈Gamma0 N ∧
        δ•newZ p (newZ p z i) j=mulN hp (γ•z) := by
  have hp₀ := (Fact.out:p.Prime)
  have hpc : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp₀.ne_zero
  have hc : p.Coprime N := hp₀.coprime_iff_not_dvd.mpr hn
  cases i with
  | none =>
    cases j with
    | none =>
      refine ⟨1,1,(Gamma0 N).one_mem,(Gamma0 N).one_mem,?_⟩
      rw [one_smul,one_smul]
      apply UpperHalfPlane.ext
      change (p:ℂ)*(p*z)=((p^2:ℕ):ℂ)*z
      push_cast
      ring
    | some j =>
      have hj : j.val≠0 := fun e=>hne (congrArg some (Fin.ext e))
      have hcj := hp₀.coprime_iff_not_dvd.mpr
        (show ¬p∣j.val from fun h=>j.isLt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) h))
      have hcd : (p*N).Coprime (p+j.val*N) := by
        rw [Nat.coprime_mul_iff_left,Nat.coprime_add_mul_right_right]
        exact ⟨by rw [Nat.coprime_self_add_right];exact Nat.coprime_mul_iff_right.mpr ⟨hcj,hc⟩,hc.symm⟩
      apply rotate hp (show p*p=p^2 by ring) hcd
      change (p:ℂ)*z+j.val=(((p:ℂ)*z+j.val)/p)*p
      exact (div_mul_cancel₀ _ hpc).symm
  | some i =>
    cases j with
    | none => exact (hne rfl).elim
    | some j =>
      let b := i.val+p*j.val
      have hcd : (1*N).Coprime (p^2+b*N) := by
        rw [one_mul,Nat.coprime_add_mul_right_right]
        exact hc.symm.pow_right 2
      apply rotate hp (show 1*p^2=p^2 by ring) hcd
      change ((1:ℕ):ℂ)*z+b=((((z:ℂ)+i.val)/p+j.val)/p)*((p^2:ℕ):ℂ)
      dsimp [b]
      push_cast
      field_simp
      ring

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! Ongoing q-isogenies persist along arbitrary variations
by a different prime p, preserving the chosen representatives of
the old N-cover on both sides, not just matching j-values. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 880000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open UpperHalfPlane ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM Velu
open ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Frame ReciprocalSums.ComplexMultiplication.Norm
open scoped Classical

variable {ιc:AA→+*ℂ} {N p q:ℕ} {T S:Tables ιc N} {z:ℂ}

structure Edge (q:ℕ) (T S:Tables ιc N) where
  cover : Cover T.src S.src (ZMod q)
  same : ∀i:ZMod N,T.cover.rep i=S.cover.rep i

theorem Edge.along (h:Edge q T S) (hs:Lift T.src S.src z) :
    Lift T.tgt S.tgt z := by
  intro y
  constructor
  · intro hy
    obtain ⟨i,hi⟩ := S.cover.all y hy
    obtain ⟨k,hk⟩ := (hs _).mp hi
    rw [←h.same] at hk
    rw [sub_right_comm] at hk
    refine ⟨k,?_⟩
    simpa only [sub_add_cancel] using T.tgt.lattice.add_mem
      (T.cover.le hk) (T.cover.mem i)
  · rintro ⟨k,hk⟩
    obtain ⟨i,hi⟩ := T.cover.all _ hk
    rw [h.same,sub_right_comm] at hi
    simpa only [sub_add_cancel] using S.tgt.lattice.add_mem
      (S.cover.le ((hs _).mpr ⟨k,hi⟩)) (S.cover.mem i)

variable [Fact q.Prime] [Fact p.Prime]

def edge (T:Tables ιc N) (hq:2<q) (hn:¬q∣N) (l:Option (ZMod q)) :
    Edge q T (raised T hq hn l) :=
  ⟨T.top.coverRay l,fun _=>rfl⟩

def Edge.perm (h:Edge q T S) (hc:¬p∣q) : Equiv.Perm (Option (ZMod p)) :=
  Equiv.ofBijective _ (paired_directions h.cover hc)

def Edge.up (h:Edge q T S) (hp:2<p) (hn:¬p∣N) (hc:¬p∣q) (l:Option (ZMod p)) :
    Edge q (raised T hp hn l) (raised S hp hn (h.perm hc l)) :=
  ⟨Velu.across h.cover T.top S.top hc l,h.same⟩

theorem Edge.reindex (h:Edge q T S) (hq:2<q) (hn:¬q∣N) (hN:1<N) :
    ∃ l:Option (ZMod q),js S=js (raised T hq hn l) := by
  obtain ⟨C,_⟩ := oriented_chart T hN
  obtain ⟨i,hi⟩ := change_chart C h.cover
  obtain ⟨e,he⟩ := shared T hn C
  obtain ⟨l,rfl⟩ := e.surjective i
  refine ⟨l,?_⟩
  funext j
  fin_cases j
  · apply inv_injective
    apply ιc.injective
    change ιc ((jr S.top.μ)⁻¹) = ιc ((jr (raised T hq hn l).top.μ)⁻¹)
    rw [jr_cusp S.top,jr_cusp (raised T hq hn l).top]
    exact congrArg (fun L:Submodule ℤ ℂ=>cusp L.toAddSubgroup) (hi.unique (he l).1)
  · apply inv_injective
    apply ιc.injective
    change ιc ((jr S.bot.μ)⁻¹) = ιc ((jr (raised T hq hn l).bot.μ)⁻¹)
    rw [jr_cusp S.bot,jr_cusp (raised T hq hn l).bot]
    exact congrArg (fun L:Submodule ℤ ℂ=>cusp L.toAddSubgroup) ((h.along hi).unique (he l).2)

/-! In particular when the p-step returns, both sides
of the transported q-isogeny return at once. -/
variable {L M L' M':PeriodPair}

def Scaled (p:ℕ) (L M:PeriodPair) : Prop :=
  ∀x:ℂ,x∈M.lattice ↔ (p:ℂ)*x∈L.lattice

theorem Scaled.target (hs:Scaled p L L') (hn:¬p∣N)
    (C:Cover L M (ZMod N)) (D:Cover L' M' (ZMod N))
    (he:∀i,C.rep i=D.rep i) : Scaled p M M' := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := D.all x hx
    rw [←he] at hi
    have h := (hs _).mp hi
    rw [mul_sub] at h
    simpa only [sub_add_cancel] using M.lattice.add_mem (C.le h)
      (show (p:ℂ)*C.rep i ∈ M.lattice by rw [←nsmul_eq_mul]; exact
        M.lattice.toAddSubgroup.nsmul_mem (C.mem i) p)
  · intro hx
    obtain ⟨i,hi⟩ := C.all _ hx
    let v := ZMod.unitOfCoprime p ((Fact.out:p.Prime).coprime_iff_not_dvd.mpr hn)
    let j := (↑v⁻¹:ZMod N)*i
    have hj : p • j = i := by
      rw [nsmul_eq_mul,←ZMod.coe_unitOfCoprime p
        ((Fact.out:p.Prime).coprime_iff_not_dvd.mpr hn)]
      change (v:ZMod N)*((↑v⁻¹:ZMod N)*i)=i
      rw [← mul_assoc,Units.mul_inv,one_mul]
    have hr := C.nrep p j
    rw [hj,nsmul_eq_mul] at hr
    have hz := L.lattice.sub_mem hi hr
    rw [sub_sub_sub_cancel_right,←mul_sub,he] at hz
    simpa only [sub_add_cancel] using M'.lattice.add_mem (D.le ((hs _).mpr hz)) (D.mem j)

theorem Scaled.same_cusp (hs:Scaled p L M) :
    cusp L.lattice.toAddSubgroup=cusp M.lattice.toAddSubgroup := by
  have hp:(p:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  have he : L.lattice.toAddSubgroup=scale (p:ℂ) M.lattice.toAddSubgroup := by
    ext x
    constructor
    · intro hx
      refine ⟨x/p,(hs _).mpr ?_,show (p:ℂ)*(x/p)=x from mul_div_cancel₀ x hp⟩
      rw [mul_div_cancel₀ x hp]
      exact hx
    · rintro ⟨y,hy,rfl⟩
      exact (hs _).mp hy
  rw [he,cusp_scale _ hp]

theorem Scaled.same_js (hs:Scaled p T.src S.src) (hn:¬p∣N)
    (he:∀i,T.cover.rep i=S.cover.rep i) : js S=js T := by
  funext j
  fin_cases j
  · exact inv_injective (ιc.injective ((jr_cusp S.top).trans
      (hs.same_cusp.symm.trans (jr_cusp T.top).symm)))
  · have hu := hs.target hn T.cover S.cover he
    exact inv_injective (ιc.injective ((jr_cusp S.bot).trans
      (hu.same_cusp.symm.trans (jr_cusp T.bot).symm)))

theorem Edge.returned (h:Edge q T S) (hp:2<p) (hn:¬p∣N) (hc:¬p∣q)
    (l k:Option (ZMod p))
    (hs:Scaled p T.src (raised (raised T hp hn l) hp hn k).src) :
    js (raised (raised T hp hn l) hp hn k)=js T ∧
    js (raised (raised S hp hn (h.perm hc l)) hp hn ((h.up hp hn hc l).perm hc k))=js S := by
  refine ⟨hs.same_js hn (fun _=>rfl),?_⟩
  let h' := (h.up hp hn hc l).up hp hn hc k
  have hu := hs.target hc h.cover h'.cover (fun _=>rfl)
  exact hu.same_js hn (fun _=>rfl)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! The forward branch cannot suffer a double bad
specialization; the unique reverse branch coincides as a labelled
cyclic pair on both sides of every simultaneous q-edge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 930000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open UpperHalfPlane ReciprocalSums.ModularForms Filter CongruenceSubgroup
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM QSeries Velu
open scoped Classical MatrixGroups

variable {ιc:AA→+*ℂ} {N p q B:ℕ} {T S:Tables ιc N} {z w:ℍ}
  {M:Model} {k:Type} [Field k] {ρ:ZI→+*k}
  {L D:PeriodPair} {u:ℂ} {hN:1<N}

theorem periods_scale (h:periods L u z 1)
    (h':periods D (u/p) w 1) (hp:(p:ℂ)≠0)
    (c:ℤ) (hc:(w:ℂ)=z+c) : Scaled p L D := by
  intro x
  rw [h',h,hc]
  simp only [Nat.cast_one,div_one]
  constructor
  · rintro ⟨a,b,rfl⟩
    refine ⟨a,a*c+b,?_⟩
    push_cast
    field_simp
    ring
  · rintro ⟨a,b,he⟩
    refine ⟨a,b-a*c,mul_left_cancel₀ hp ?_⟩
    rw [he]
    push_cast
    field_simp
    ring

theorem periods_return [Fact p.Prime] (i:Option (Fin p)) (h:periods L u z 1)
    (h':periods D (newW (newW u i) (back i)) (newZ p (newZ p z i) (back i)) 1) :
    Scaled p L D := by
  have hp:(p:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  cases i with
  | none =>
    apply periods_scale h h' hp 0
    change ((p:ℂ)*z+(0:ℕ))/p=(z:ℂ)+(↑(0:ℤ):ℂ)
    simp [hp]
  | some i =>
    apply periods_scale h h' hp i.val
    change (p:ℂ)*(((z:ℂ)+i.val)/p)=(z:ℂ)+↑(i.val:ℤ)
    rw [mul_div_cancel₀ _ hp,Int.cast_natCast]

theorem head_at (h:ιc ∘ js T=bothJ hN z) :
    head M N z=ιc (coords M (js T) 2) := by
  rw [head,chart_val M hN,←h,←coords_map]
  rfl

theorem fwd {hp₂:1<p^2} (hs:Safety M N p B hp₂ ιc)
    [Fact q.Prime] [CharP k q] {hq:2<q} {hn:¬q∣N}
    (hb:B<q) (ht:JFrob T hq hn ρ) (hu:JFrob S hq hn ρ)
    (hz:ιc ∘ js T=bothJ hN z) (hw:ιc ∘ js S=bothJ hN w)
    (γ δ:SL(2,ℤ)) (hg:γ∈Gamma0 N) (hd:δ∈Gamma0 N)
    (he:δ•w=mulN hp₂ (γ•z)) (hbad:¬Ready M ρ T) : Ready M ρ S := by
  by_contra hbad'
  obtain ⟨x,hx,_⟩ := ht
  obtain ⟨y,hy,_⟩ := hu
  have zero {A:Tables ιc N} {r:Fin 2→k}
      (hr:∀i,Sp ρ (js A i) (r i)) (hb':¬Ready M ρ A) :
      Sp ρ (coords M (js A) 2) 0 := by
    have h := coords_sp M hr 2
    have he' : coords M r 2=0 := by
      by_contra hn'
      exact hb' ⟨2,_,hn',h⟩
    rwa [he'] at h
  have hu₁ := hz.trans (both_fixed hN hg z).symm
  have hv₁ := hw.trans (both_fixed hN hd w).symm
  rw [he] at hv₁
  exact hs q hb k ρ (γ•z) (js T 0) _ _
    (congrFun hu₁ 0).symm (mem_store.mpr ⟨x 0,hx 0⟩)
    (head_at hu₁) (head_at hv₁) (zero hx hbad) (zero hy hbad')

variable [Fact p.Prime] (hp:2<p) (hn:¬p∣N)

def C2 (T:Tables ιc N) (i j:Option (ZMod p)) := raised (raised T hp hn i) hp hn j

include hp hn in
theorem visit (hN:1<N) {hp₂:1<p^2} (hs:Safety M N p B hp₂ ιc)
    [Fact q.Prime] [CharP k q] {hq:2<q} {hnq:¬q∣N}
    (hb:B<q) (ht:JFrob T hq hnq ρ)
    (hu:∀i j,JFrob (C2 hp hn T i j) hq hnq ρ)
    (hbad:¬Ready M ρ T) (i:Option (ZMod p)) :
    ∃j:Option (ZMod p),Scaled p T.src (C2 hp hn T i j).src ∧
      ∀l:Option (ZMod p), l≠j → Ready M ρ (C2 hp hn T i l) := by
  obtain ⟨C,hC⟩ := oriented_chart T hN
  obtain ⟨e,he⟩ := shared T hn C
  have h₀:periods T.src C.w C.z 1 := by
    intro x;simpa only [Nat.cast_one,div_one] using! C.mem x
  have h₁:periods T.tgt C.w C.z N := hC
  have hz:¬p∣1 := (Fact.out:p.Prime).not_dvd_one
  have hp₀:(p:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  have nz (w:ℂ) (hw:w≠0) (j:Option (Fin p)) : newW w j≠0 := by
    cases j with
    | none => exact div_ne_zero hw hp₀
    | some => exact hw
  have hx:periods (raised T hp hn i).src (newW C.w (e i)) (newZ p C.z (e i)) 1 :=
    update hz (e i) h₀ (he i).1
  have hy:periods (raised T hp hn i).tgt (newW C.w (e i)) (newZ p C.z (e i)) N :=
    update hn (e i) h₁ (he i).2
  let F:Chart (raised T hp hn i).src.lattice.toAddSubgroup :=
    ⟨newW C.w (e i),newZ p C.z (e i),nz _ C.nw (e i),fun x=>by simpa only [Nat.cast_one,div_one] using! hx x⟩
  obtain ⟨f,hf⟩ := shared (raised T hp hn i) hn F
  obtain ⟨j,hj⟩ := f.surjective (back (e i))
  refine ⟨j,?_,?_⟩
  · apply periods_return (e i) h₀
    rw [←hj]
    exact update hz (f j) hx (hf j).1
  · intro l hne
    obtain ⟨γ,δ,hg,hd,ha⟩ := across hp₂ hn C.z (e i) (f l)
      (fun h=>hne (f.injective (h.trans hj.symm)))
    have hw : ιc ∘ js (C2 hp hn T i l)=bothJ hN (newZ p (newZ p C.z (e i)) (f l)) :=
      shaped hN _ _ (nz _ F.nw (f l)) (update hz (f l) hx (hf l).1)
        (update hn (f l) hy (hf l).2)
    exact fwd hs hb ht (hu i l) (shaped hN _ _ C.nw h₀ h₁)
      hw γ δ hg hd ha hbad

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! For every variable upper point, even one whose reduction
hits a base point of the chosen homogeneous model, the q-Frobenius
identity on the target holds after a single fixed integer multiplication.
This integer depends on the chart and the target, not on the auxiliary q
or on any of the old auxiliary conductors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 990000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM QSeries Velu
open ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage WeierstrassCurve
open scoped Classical
variable {ιc:AA→+*ℂ} {N p q B:ℕ} {T S:Tables ιc N}
  {M:Model} {k:Type} [Field k] {ρ:ZI→+*k}
  {m:ℚ} {b:ℕ→ℤ} {U:ℂ→+Points (m:ℂ)} {c:ℂ} {hN:1<N}
  [Fact p.Prime] [Fact q.Prime] [CharP k q]
  {γ:Γ ℚ} {f:Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m q k}

def loss (m:ℚ) (p:ℕ) [Fact p.Prime] : ℤ :=
  (pointTrace m p)^2 - ((p:ℤ)+1)

theorem loss_ne (m:ℚ) (hp:3<p) : loss m p≠0 := by
  intro he
  have h : (pointTrace m p)^2=(p:ℤ)+1 := sub_eq_zero.mp he
  have hn : (pointTrace m p).natAbs ^ 2=p+1 := by
    have h' := congrArg Int.natAbs h
    rw [Int.natAbs_pow,←Nat.cast_add_one,Int.natAbs_natCast] at h'
    exact h'
  generalize (pointTrace m p).natAbs=t at hn
  have ht:2<t := by nlinarith
  have hf : p=(t-1)*(t+1) := by
    zify [show 1≤t by omega] at hn ⊢
    nlinarith
  have hv := (Fact.out:p.Prime).eq_one_or_self_of_dvd (t-1) ⟨t+1,hf⟩
  rcases hv with ho|ho
  · omega
  · nlinarith

def Window (M:Model) (m:ℚ) (T:Tables ιc N) (hp:2<p) (hn:¬p∣N) : Prop :=
  Regular M m T ∧ (∀i,Regular M m (raised T hp hn i)) ∧
    ∀i j,Regular M m (C2 hp hn T i j)

variable (hp:2<p) (hn:¬p∣N) (hc:¬p∣q)

theorem Window.step {hp:2<p} {hn:¬p∣N}
    (hw:Window M m T hp hn) (h:Param M m hN b U c) (hb:Allow N b)
    {G:Type*} [AddCommGroup G] (F:Geom m→+G) (i:Option (ZMod p)) :
    (∑ j,F (image M m (C2 hp hn T i j)))=
      pointTrace m p • F (image M m (raised T hp hn i)) := by
  unfold C2
  rw [← map_sum,geometric hp hn h hb (hw.2.1 i) (hw.2.2 i),map_zsmul]

theorem Window.total {hp:2<p} {hn:¬p∣N}
    (hw:Window M m T hp hn) (h:Param M m hN b U c) (hb:Allow N b)
    {G:Type*} [AddCommGroup G] (F:Geom m→+G) (e:Equiv.Perm (Option (ZMod p)))
    (g:Option (ZMod p)→Equiv.Perm (Option (ZMod p))) :
    (∑ i,∑ j,F (image M m (C2 hp hn T (e i) (g i j))))=
      (pointTrace m p)^2 • F (image M m T) := by
  calc
    _ = ∑ i, pointTrace m p • F (image M m (raised T hp hn (e i))) := by
      refine Finset.sum_congr rfl (fun i _=>?_ )
      exact (Equiv.sum_comp (g i) (fun j=>F (image M m (C2 hp hn T (e i) j)))).trans
        (hw.step h hb F (e i))
    _ = _ := by
      rw [← Finset.smul_sum,Equiv.sum_comp e (fun i=>F (image M m (raised T hp hn i))),
        ← map_sum,geometric hp hn h hb hw.1 hw.2.1,map_zsmul,←mul_smul,pow_two]

def frobMap (f:Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m q k) :
    Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m q k :=
  (ReciprocalSums.EllipticCurves.Inert.frob k (muBar m q)).comp f

variable {hq:2<q} {hnq:¬q∣N}
theorem Edge.agree (E':Edge q T S)
    (h:Param M m hN b U c) (hd:(E (ι ℚ m)).Δ≠0) (hm:m.den<q)
    (hf:(E (muBar m q)).Δ≠0) (red:Reduction m q ρ γ f)
    (ht:JFrob T hq hnq ρ) (hr:Regular M m T) (hr':Ready M ρ T) :
    f (image M m S)=frobMap f (image M m T) := by
  obtain ⟨i,hi⟩ := E'.reindex hq hnq hN
  have hx : image M m S=image M m (raised T hq hnq i) := by rw [image,image,hi]
  rw [hx]
  exact (frobenius_image M hq hnq hd hm hf red ht hr hr'
    (fun _=>param_eq h _) i).2

include hp hn hc in
theorem Edge.detour (E':Edge q T S) {hp₂:1<p^2}
    (h:Param M m hN b U c) (hallow:Allow N b) (hd:(E (ι ℚ m)).Δ≠0)
    (hm:m.den<q) (hf:(E (muBar m q)).Δ≠0) (red:Reduction m q ρ γ f)
    (hs:Safety M N p B hp₂ ιc) (hb:B<q)
    (ht:JFrob T hq hnq ρ) (hu:∀i j,JFrob (C2 hp hn T i j) hq hnq ρ)
    (hT:Window M m T hp hn) (hS:Window M m S hp hn) :
    f (loss m p • image M m S)=ReciprocalSums.EllipticCurves.Inert.frob k (muBar m q)
      (f (loss m p • image M m T)) := by
  change f (loss m p • image M m S)=frobMap f (loss m p • image M m T)
  rw [map_zsmul,map_zsmul]
  by_cases hr:Ready M ρ T
  · rw [E'.agree h hd hm hf red ht hT.1 hr]
  let e := E'.perm hc
  let g (i:Option (ZMod p)) := (E'.up hp hn hc i).perm hc
  let H (i j:Option (ZMod p)) :=
    f (image M m (C2 hp hn S (e i) (g i j))) -
    frobMap f (image M m (C2 hp hn T i j))
  let R := f (image M m S)-frobMap f (image M m T)
  have hs₁ (i:Option (ZMod p)) : ∑ j,H i j=R := by
    obtain ⟨j,hj,hj'⟩ := visit hp hn hN hs hb ht hu hr i
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · obtain ⟨hl,hr⟩ := E'.returned hp hn hc i j hj
      unfold R H C2
      simp only [image,hl,hr,e,g]
    · intro l _ hl
      exact sub_eq_zero.mpr (((E'.up hp hn hc i).up hp hn hc l).agree
        h hd hm hf red (hu i l) (hT.2.2 i l) (hj' l hl))
  have hs₂ : (∑ i,∑ j,H i j)=(pointTrace m p)^2 • R := by
    unfold H R
    simp only [Finset.sum_sub_distrib,smul_sub]
    exact congrArg₂ (· - ·) (hS.total h hallow f e g)
      (hT.total h hallow (frobMap f) (Equiv.refl _) (fun _=>Equiv.refl _))
  have hs₃:(pointTrace m p)^2 • R=((p:ℤ)+1) • R := by
    rw [←hs₂]
    simp only [hs₁,Finset.sum_const,Finset.card_univ,Fintype.card_option,ZMod.card]
    rw [←Nat.cast_add_one,natCast_zsmul]
  rw [←sub_eq_zero,←smul_sub]
  exact show loss m p • R=0 by rw [loss,sub_smul,hs₃,sub_self]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! The pointwise hypothesis at q is required only on
the *original* table. It propagates through the fixed two-tier
neighbourhood, and permits the same bad denominators there. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 990000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM QSeries Velu
open ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.TameLine WeierstrassCurve
open ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Frame ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.EllipticCurves.CM.RealSlope
open scoped Classical
variable {ιc:AA→+*ℂ} {N p q B r:ℕ} {T S:Tables ιc N} {L D:PeriodPair}
  {M:Model} {k:Type} [Field k] {ρ:ZI→+*k} {χ:Quad ℚ}
  {m:ℚ} {b:ℕ→ℤ} {U:ℂ→+Points (m:ℂ)} {c:ℂ} {hN:1<N}
  [Fact p.Prime] [Fact q.Prime] [CharP k q]
  {γ:Γ ℚ} {f:Geom m→+ReciprocalSums.EllipticCurves.Good.fiber m q k}

omit [Fact q.Prime] in
theorem old_cover (C:Cover L D (ZMod p)) (hp:2<p) (hc:¬q∣p) : OldStep q L D := by
  refine ⟨C.le,p,(Fact.out:p.Prime).odd_of_ne_two hp.ne',hc,?_⟩
  intro u
  obtain ⟨j,hj⟩ := C.all _ u.property
  have hu : p • C.rep j∈L.lattice := by
    have ht : p • j=0 := by simp [nsmul_eq_mul]
    simpa only [ht,C.zero,sub_zero] using C.nrep p j
  simpa only [smul_sub,sub_add_cancel] using
    L.lattice.add_mem (L.lattice.toAddSubgroup.nsmul_mem hj p) hu

structure Original (q:ℕ) (ρ:ZI→+*k) (ω:ℂ) (T:Tables ιc N) : Prop where
  top : OldAt ρ q T.top.μ
  bot : OldAt ρ q T.bot.μ
  src : ReciprocalSums.ComplexMultiplication.Norm.Stable q ω T.src
  tgt : ReciprocalSums.ComplexMultiplication.Norm.Stable q ω T.tgt

variable {ω:ℂ}

theorem Original.step (h:Original q ρ ω T) (hq:2<q) (hp:2<p)
    (hn:¬p∣N) (hc:¬q∣p) (l:Option (ZMod p)) :
    Original q ρ ω (raised T hp hn l) := by
  have s := old_cover (T.top.coverRay l) hp hc
  have t := old_cover (T.bot.coverRay (direction (qray T.cover l))) hp hc
  obtain ⟨A,hA⟩ := s.advance hq T.top h.top
  obtain ⟨D,hD⟩ := t.advance hq T.bot h.bot
  exact ⟨remark hq A hA _ rfl,remark hq D hD _ rfl,s.stable h.src,t.stable h.tgt⟩

variable [IsAlgClosed k] [NeZero N] {W:Form r N}

theorem Original.detour (h:Original q ρ W.w T) (E':Edge q T S)
    {σ:inertiaOver χ ρ} (hi:¬IsSquare (-(r:ZMod q))) (hσ:Universal q (q+1) σ)
    (hp:2<p) (hn:¬p∣N) (hc:¬p∣q) (hq:2<q) (hnq:¬q∣N) {hp₂:1<p^2}
    (he:Param M m hN b U c) (ha:Allow N b) (hd:(E (ι ℚ m)).Δ≠0)
    (hm:m.den<q) (hf:(E (muBar m q)).Δ≠0) (red:Reduction m q ρ γ f)
    (hs:Safety M N p B hp₂ ιc) (hb:B<q)
    (hT:Window M m T hp hn) (hS:Window M m S hp hn) :
    f (loss m p • image M m S)=ReciprocalSums.EllipticCurves.Inert.frob k (muBar m q)
      (f (loss m p • image M m T)) := by
  have hw:¬q∣p := by
    intro e
    have heq := (Nat.prime_dvd_prime_iff_eq (Fact.out:q.Prime) (Fact.out:p.Prime)).mp e
    exact hc (dvd_of_eq heq.symm)
  have hg (T:Tables ιc N) (h:Original q ρ W.w T) : JFrob T hq hnq ρ :=
    (j_pair (f:=W) hq hnq hi hσ h.top h.bot h.src h.tgt).2
  exact Edge.detour hp hn hc E' he ha hd hm hf red hs hb (hg _ h)
    (fun i j=>hg _ ((h.step hq hp hn hw i).step hq hp hn hw j)) hT hS

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
