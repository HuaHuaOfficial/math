import DotsCMKappa
import ReceiverCMDeltaTable

/-! CP310. Read the analytic discriminant quotient for any genuine
two-coset, in the same sheet, without presupposing that either lattice
lies in the original disk. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.WD
open PeriodPair DotsCM.Analytic DotsCM.Analytic.Frame AstraSelmer G5.AstraFrob
open scoped Classical

theorem nonzero_period (L : PeriodPair) : Delta L.lattice.toAddSubgroup≠0 := by
  have h₂ : L.ω₂ ≠ 0 := by
    intro h
    exact one_ne_zero (LinearIndependent.pair_iff.mp L.indep 0 1
      (by rw [zero_smul,one_smul,zero_add,h])).2
  let r := L.ω₁/L.ω₂
  have hi : r.im ≠ 0 := by
    intro h
    have e : (r.re:ℂ)=r := Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans h.symm)
    apply one_ne_zero (α:=ℝ)
    apply (LinearIndependent.pair_iff.mp L.indep 1 (-r.re) ?_).1
    rw [one_smul,Complex.real_smul,Complex.ofReal_neg,e,neg_mul,
      show r * L.ω₂=L.ω₁ from div_mul_cancel₀ _ h₂,add_neg_cancel]
  have hx : ∃ s : ℤ, s*s=1 ∧ 0<((s:ℂ)*r).im := by
    rcases lt_or_gt_of_ne hi with h|h
    · exact ⟨-1,by decide,by simpa using h⟩
    · exact ⟨1,by decide,by simpa using h⟩
  obtain ⟨s,hs,hsr⟩ := hx
  have hex (m n : ℤ) :
      L.ω₂*((m:ℂ)*(s*r)+n)=((m*s:ℤ):ℂ)*L.ω₁+n*L.ω₂ := by
    dsimp [r]
    rw [Int.cast_mul]
    field_simp <;> ring
  let C : Chart L.lattice.toAddSubgroup := {
    w := L.ω₂
    z := ⟨(s:ℂ)*r,hsr⟩
    nw := h₂
    mem := by
      intro x
      change x∈L.lattice ↔ ∃ a b:ℤ, x=L.ω₂*(a*(s*r)+b)
      rw [PeriodPair.mem_lattice]
      constructor
      · rintro ⟨m,n,rfl⟩
        exact ⟨m*s,n,by rw [hex,mul_assoc m,hs,mul_one]⟩
      · rintro ⟨m,n,rfl⟩
        exact ⟨m*s,n,(hex _ _).symm⟩ }
  rw [Delta_chart C]
  exact C.value_ne

variable {L : PeriodPair} {ι : AA →+* ℂ} {a b z : ℂ}
  (H : DotsCM.Analytic.Frame ι L a b)

include H in
theorem marked : WP.Mark L a b :=
  ⟨H.D.ha,H.D.ta,H.D.hb,H.D.tb,
   fun h => H.D.hd ((WP.nequiv L H.D.hb H.D.ha).mpr (.inl h))⟩

theorem half_values {x : AA} (hn : z∉L.lattice) (hc : z+z∈L.lattice)
    (he : ι x=WP.x L a b z) : x=0 ∨ x=1 ∨ x=H.μ := by
  have eq := (WP.cubic_x L H.D.ha H.D.ta H.D.hb H.D.tb H.D.hd hn).symm
  rw [WP.zero_two L hc,zero_div,zero_pow (by decide : 2≠0)] at eq
  have e := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr H.D.hd)
  rw [mul_eq_zero,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,←he,←H.eq] at e
  rcases e with (((h|h)|h)|h)
  · norm_num at h
  · exact .inl (ι.injective (h.trans (map_zero ι).symm))
  · exact .inr (.inl (ι.injective (h.trans (map_one ι).symm)))
  · exact .inr (.inr (ι.injective h))

include H in
theorem upper (hn : z∉L.lattice) (hc : z+z∈L.lattice) :
    ∃ U : PeriodPair, WP.Cover L U 1 z := by
  have h₂ : (2:ℕ) • z∈L.lattice := by rwa [two_smul]
  let t : grid L := ⟨z,2,by decide,h₂⟩
  obtain ⟨v,hv⟩ := H.enumerate (n:=2) t h₂
  have hne : v≠0 := by
    intro h
    exact hn ((H.D.zero ι H.eq t).mp (hv.symm.trans (by rw [h,map_zero])))
  obtain ⟨u,hu⟩ := direction_scale hne
  let l := direction v
  let C := H.coverRay l
  have hr : C.rep 1-z∈L.lattice := by
    apply (H.D.residue ι H.eq (repRay L l 1) t).mp
    rw [table_ray,←hv]
    have ho : (u:ZMod 2).val=1 := by
      exact (show ∀w:(ZMod 2)ˣ,(w:ZMod 2).val=1 by decide) u
    rw [ho,one_smul] at hu
    exact congrArg (H.entry 2) hu.symm
  have hu' : z∈(neighbour L l).lattice := by
    simpa only [sub_sub_cancel] using (neighbour L l).lattice.sub_mem (C.mem 1) (C.le hr)
  refine ⟨neighbour L l,one_ne_zero,hn,hc,?_⟩
  intro w
  rw [one_mul]
  constructor
  · intro hw
    obtain ⟨i,hi⟩ := C.all _ hw
    rcases (show ∀i:ZMod 2,i=0 ∨ i=1 by decide) i with h|h
    · exact .inl (by rwa [h,C.zero,sub_zero] at hi)
    · rw [h] at hi
      right
      simpa only [sub_add_sub_cancel] using L.lattice.add_mem hi hr
  · rintro (h|h)
    · exact C.le h
    · simpa only [sub_add_cancel] using (neighbour L l).lattice.add_mem (C.le h) hu'

theorem detect (S : AddSubgroup ℂ) {x : AA} (hn : z∉L.lattice) (hc : z+z∈L.lattice)
    (hs : ∀ w : ℂ, w∈S ↔ w∈L.lattice ∨ w-z∈L.lattice)
    (he : ι x=WP.x L a b z) :
    ι (kappa x H.μ)=Delta S/Delta L.lattice.toAddSubgroup := by
  obtain ⟨U,c⟩ := upper H hn hc
  have hU : U.lattice.toAddSubgroup=S := by
    apply AddSubgroup.ext
    intro w
    rw [hs]
    change w∈U.lattice ↔ _
    simpa only [one_mul] using c.pre w
  rw [←hU,Return.map_kappa,he,H.eq]
  exact (transfer c (marked H) (nonzero_period _) (nonzero_period _)).2.symm

end DotsCurve.Center.Receiver.CM.WD
#print axioms DotsCurve.Center.Receiver.CM.WD.nonzero_period
#print axioms DotsCurve.Center.Receiver.CM.WD.half_values
#print axioms DotsCurve.Center.Receiver.CM.WD.upper
#print axioms DotsCurve.Center.Receiver.CM.WD.detect
