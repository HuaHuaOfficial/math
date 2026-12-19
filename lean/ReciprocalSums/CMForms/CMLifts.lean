import ReciprocalSums.CMForms.CMActiveOrbit

/-! Normalize all q-neighbours using the very same oriented
period chart on the source and target.  The permutation is found from
the old source; it is not separately re-chosen on the target. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Frame ReciprocalSums.ComplexMultiplication.Norm
open scoped Classical
variable {L M : PeriodPair} {q N : ℕ} [Fact q.Prime]
    {ι : AA →+* ℂ} {a b : ℂ}

def Lift (L M : PeriodPair) (s : ℂ) : Prop :=
  ∀ x : ℂ, x∈M.lattice ↔ ∃ k : ℤ, x-k*s∈L.lattice

theorem Lift.unique {D : PeriodPair} {s : ℂ} (h : Lift L M s) (h' : Lift L D s) :
    M.lattice=D.lattice := by
  ext z
  exact (h z).trans (h' z).symm

theorem as_lift (C : Cover L M (ZMod q)) {j : ZMod q} (hj : j≠0) {s : ℂ}
    (he : s-C.rep j∈L.lattice) : Lift L M s := by
  have hm : s∈M.lattice := by
    simpa only [sub_add_cancel] using M.lattice.add_mem (C.le he) (C.mem j)
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := C.all _ hx
    let k := (i/j).val
    have hn : k • j=i := by rw [nsmul_eq_mul,show (k:ZMod q)=i/j from
      ZMod.natCast_zmod_val _,div_mul_cancel₀ _ hj]
    have hk := C.nrep k j
    rw [hn,nsmul_eq_mul] at hk
    refine ⟨k,?_⟩
    have hr := L.lattice.smul_mem (k:ℤ) he
    rw [zsmul_eq_mul,Int.cast_natCast,mul_sub] at hr
    rw [Int.cast_natCast]
    convert L.lattice.sub_mem hi (L.lattice.add_mem hr hk) using 1
    abel
  · rintro ⟨k,hk⟩
    have hm' := M.lattice.smul_mem k hm
    rw [zsmul_eq_mul] at hm'
    simpa only [sub_add_cancel] using M.lattice.add_mem (C.le hk) hm'

def row₁ : Option (Fin q) → ℤ
  | none => 0
  | some _ => 1

def row₂ : Option (Fin q) → ℤ
  | none => 1
  | some i => i.val

def branchRep (w z : ℂ) (i : Option (Fin q)) :=
  w * ((row₁ i:ℂ)*z+(row₂ i:ℂ))/(q:ℂ)

theorem branchRep_none (w z : ℂ) : branchRep w z (none : Option (Fin q)) = w/q := by
  simp [branchRep,row₁,row₂]

theorem branchRep_some (w z : ℂ) (i : Fin q) :
    branchRep w z (some i) = w*(z+(i.val:ℂ))/q := by
  simp [branchRep,row₁,row₂]

private theorem row_scale (u v : ZMod q) (h : u=0 → v≠0) :
    ∃ (i : Option (Fin q)) (j : ZMod q), j≠0 ∧
      j*u=(row₁ i:ZMod q) ∧ j*v=(row₂ i:ZMod q) := by
  by_cases hu : u=0
  · exact ⟨none,v⁻¹,inv_ne_zero (h hu),by simp [row₁,hu],by simp [row₂,h hu]⟩
  refine ⟨some ⟨(u⁻¹*v).val,(u⁻¹*v).val_lt⟩,u⁻¹,inv_ne_zero hu,
    by simp [row₁,hu],?_⟩
  simp only [row₂,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem change_chart (C : Chart L.lattice.toAddSubgroup) (P : Cover L M (ZMod q)) :
    ∃ i : Option (Fin q), Lift L M (branchRep C.w C.z i) := by
  have hq := (Fact.out : q.Prime).ne_zero
  have hz : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr hq
  have hh : (q:ℂ)*P.rep 1∈L.lattice := by
    simpa only [nsmul_eq_mul,ZMod.natCast_self,zero_mul,P.zero,sub_zero] using P.nrep q 1
  obtain ⟨a,b,he⟩ := (C.mem _).mp hh
  have hi : (a:ZMod q)=0 → (b:ZMod q)≠0 := by
    intro ha hb
    obtain ⟨a',rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
    obtain ⟨b',rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
    apply one_ne_zero (α:=ZMod q)
    apply P.sep
    apply (C.mem _).mpr
    refine ⟨a',b',mul_left_cancel₀ hz ?_⟩
    push_cast at he
    rw [he]
    ring
  obtain ⟨i,j,hj,ha,hb⟩ := row_scale (a:ZMod q) b hi
  have hc (u v : ℤ) (h : j*(u:ZMod q)=(v:ZMod q)) :
      ∃ d : ℤ, (j.val:ℂ)*u-v = (q:ℂ)*d := by
    have hy : (q:ℤ) ∣ (j.val:ℤ)*u-v := by
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,Int.cast_mul,Int.cast_natCast,
        ZMod.natCast_zmod_val,h,sub_self]
    obtain ⟨d,hd⟩ := hy
    refine ⟨d,?_⟩
    exact_mod_cast hd
  obtain ⟨u,hu⟩ := hc a _ ha
  obtain ⟨v,hv⟩ := hc b _ hb
  have h₀ : (j.val:ℂ)*P.rep 1-branchRep C.w C.z i∈L.lattice := by
    apply (C.mem _).mpr
    refine ⟨u,v,?_⟩
    unfold branchRep
    apply mul_left_cancel₀ hz
    rw [mul_sub,mul_left_comm _ (j.val:ℂ),he,mul_div_cancel₀ _ hz]
    linear_combination C.w*(C.z:ℂ)*hu + C.w*hv
  have h₁ := P.nrep j.val 1
  rw [nsmul_eq_mul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at h₁
  refine ⟨i,as_lift P hj ?_⟩
  simpa only [sub_sub_sub_cancel_left] using L.lattice.sub_mem h₁ h₀

theorem along (T : Tables ι N) (hn : ¬ q∣N) (l : Option (ZMod q)) {s : ℂ}
    (h : Lift T.src (neighbour T.src l) s) :
    Lift T.tgt (neighbour T.tgt (direction (qray T.cover l))) s := by
  obtain ⟨h₁,h₂⟩ := pushed T.cover T.top T.bot hn l
  have hu := neighbour_le T.tgt (direction (qray T.cover l))
  intro x
  constructor
  · intro hx
    obtain ⟨z,hz,hy⟩ := h₂ x hx
    obtain ⟨k,hk⟩ := (h z).mp hz
    exact ⟨k,by simpa only [sub_add_sub_cancel] using
      T.tgt.lattice.add_mem hy (T.cover.le hk)⟩
  · rintro ⟨k,hk⟩
    have hy : (k:ℂ)*s ∈ (neighbour T.src l).lattice :=
      (h _).mpr ⟨k,by rw [sub_self];exact T.src.lattice.zero_mem⟩
    simpa only [sub_add_cancel] using
      (neighbour T.tgt (direction (qray T.cover l))).lattice.add_mem (hu hk) (h₁ hy)

theorem shared (T : Tables ι N) (hn : ¬q∣N) (C : Chart T.src.lattice.toAddSubgroup) :
    ∃ e : Option (ZMod q) ≃ Option (Fin q), ∀ l,
      Lift T.src (neighbour T.src l) (branchRep C.w C.z (e l)) ∧
      Lift T.tgt (neighbour T.tgt (direction (qray T.cover l))) (branchRep C.w C.z (e l)) := by
  choose f hf using fun l : Option (ZMod q) => change_chart C (T.top.coverRay l)
  have h : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun r s hs => T.top.distinct ?_,by simp [ZMod.card]⟩
    exact Lift.unique (hf r) (hs.symm ▸ hf s)
  exact ⟨Equiv.ofBijective f h,fun l => ⟨hf l,along T hn l (hf l)⟩⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
end
