import DotsCMCartSquare
import DotsCMDetector

/-! CP311. Carry the actual primary two-kernel across the cartesian square.
The bottom point is taken from the dual N-isogeny, not the source. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Return
open AstraSelmer G5.AstraFrob DotsCM.Analytic DotsCM.Analytic.Frame DotsCM.Norm
open Velu
open scoped Classical

variable {ι : AA →+* ℂ} {N q : ℕ} (T : Tables ι N)

def TwoCoset (z : ℂ) := z∉T.tgt.lattice ∧ z+z∈T.tgt.lattice ∧
  ∀ w : ℂ, w∈primary T 1 ↔ w∈T.tgt.lattice ∨ w-z∈T.tgt.lattice

theorem two_coset {t : Plane 2} (ht : Active T t)
    (hu : ∀ r, Active T r → r=t) : TwoCoset T (zed T t) := by
  have h := (active_iff T t).mp ht
  have dz : (2:ℕ) • zed T t∈T.tgt.lattice := h.1.2
  refine ⟨h.2,by rwa [two_smul] at dz,fun w => ?_⟩
  constructor
  · intro hw
    obtain ⟨r,hr,hm⟩ := (decoded T 1 w).mp hw
    by_cases h₀ : r=0
    · left
      simpa only [sub_add_cancel] using
        T.tgt.lattice.add_mem hm ((zed_zero T r).mpr h₀)
    · right
      have he : r=t := hu r ⟨hr,h₀⟩
      exact he ▸ hm
  · have mem : ∀{x : ℂ}, x∈T.tgt.lattice → x∈primary T 1 :=
      fun hx => ⟨mult_period T.cover hx,T.tgt.lattice.toAddSubgroup.nsmul_mem hx _⟩
    rintro (hw|hw)
    · exact mem hw
    · simpa only [sub_add_cancel] using (primary T 1).add_mem (mem hw) h.1

theorem TwoCoset.unique {T : Tables ι N} {z : ℂ} (h : TwoCoset T z) :
    ∃! t, Active T t := by
  have hz : z∈primary T 1 := (h.2.2 z).mpr (.inr (by simp))
  obtain ⟨t,ht,hm⟩ := (decoded T 1 z).mp hz
  have hn : t≠0 := by
    intro he
    exact h.1 (by simpa only [sub_add_cancel] using
      T.tgt.lattice.add_mem hm ((zed_zero T t).mpr he))
  refine ⟨t,⟨ht,hn⟩,fun r hr => ?_⟩
  have hb := (active_iff T r).mp hr
  have hu := ((h.2.2 _).mp hb.1).resolve_left hb.2
  apply (zed_eq T r t).mp
  simpa only [sub_add_sub_cancel] using T.tgt.lattice.add_mem hu hm

theorem read_factor (h : ∃! t, Active T t) :
    ι (factor T) = Delta (primary T 1)/Delta T.tgt.lattice.toAddSubgroup := by
  obtain ⟨t,ht,hu⟩ := h
  have hz := two_coset T ht hu
  have hex : ∃ r, Active T r := ⟨t,ht⟩
  rw [factor,dite_eq_left hex,hu hex.choose hex.choose_spec]
  exact WD.detect T.bot _ hz.1 hz.2.1 hz.2.2 (on_point T t ht.2)

theorem standardize {L : PeriodPair} {a b : ℂ} (A : DotsCM.Analytic.Frame ι L a b) :
    Nonempty (DotsCM.Analytic.Frame ι L (L.ω₁/2) (L.ω₂/2)) := by
  have h : IsIntegral ℚ (WP.lam L a b) := by
    rw [←A.eq]
    exact IsIntegral.map ι.toRatAlgHom (Algebra.IsIntegral.isIntegral A.μ)
  exact realize ι (WP.standard L) ((WD.marked A).good h (WP.standard L))

variable [Fact q.Prime] (hq : 2<q) (hn : ¬q∣N) (l : Option (ZMod q))

include hq in
theorem nframe {L : PeriodPair} {a b : ℂ} (A : DotsCM.Analytic.Frame ι L a b)
    (l : Option (ZMod q)) :
    Nonempty (DotsCM.Analytic.Frame ι (neighbour L l)
      ((neighbour L l).ω₁/2) ((neighbour L l).ω₂/2)) := by
  obtain ⟨B,_⟩ := A.actual_child l hq
  exact standardize B

def raised (hq : 2<q) (hn : ¬q∣N) (l : Option (ZMod q)) : Tables ι N where
  src := neighbour T.src l
  tgt := neighbour T.tgt (direction (qray T.cover l))
  top := (nframe hq T.top l).some
  bot := (nframe hq T.bot (direction (qray T.cover l))).some
  cover := across T.cover T.top T.bot hn l

theorem raised_rep (j : ZMod N) : (raised T hq hn l).cover.rep j=T.cover.rep j := rfl

theorem carry_two {z : ℂ} (h : TwoCoset T z) : TwoCoset (raised T hq hn l) z := by
  let Y := raised T hq hn l
  have ho : Odd q := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have h₁ : T.src.lattice ≤ Y.src.lattice := neighbour_le _ _
  have h₂ : T.tgt.lattice ≤ Y.tgt.lattice := neighbour_le _ _
  have h₃ : ∀{x : ℂ},x∈Y.src.lattice → q • x∈T.src.lattice :=
    fun hx => mult_period (T.top.coverRay l) hx
  have h₄ : ∀{x : ℂ},x∈Y.tgt.lattice → q • x∈T.tgt.lattice :=
    fun hx => mult_period (T.bot.coverRay (direction (qray T.cover l))) hx
  have inv : OldStep 2 T.tgt Y.tgt :=
    ⟨h₂,q,ho,(fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)),
     fun u => h₄ u.property⟩
  have hz : z∈primary T 1 := (h.2.2 z).mpr (.inr (by simp))
  have hz' : z∈primary Y 1 := ⟨h₁ hz.1,h₂ hz.2⟩
  refine ⟨fun he => h.1 (inv.half h.2.1 he),h₂ h.2.1,fun w => ?_⟩
  constructor
  · intro hw
    have hw' : q • w ∈ primary T 1 := by
      change N • (q • w)∈T.src.lattice ∧ (2:ℕ) • (q • w)∈T.tgt.lattice
      rw [smul_comm N q,smul_comm (2:ℕ) q]
      exact ⟨h₃ hw.1,h₄ hw.2⟩
    have diff : q • w - w∈Y.tgt.lattice := by
      obtain ⟨r,hr⟩ := ho
      have ht : (2:ℕ) • w∈Y.tgt.lattice := hw.2
      rw [hr,add_smul,one_smul,add_sub_cancel_right,mul_comm 2 r,mul_smul]
      exact Y.tgt.lattice.toAddSubgroup.nsmul_mem ht _
    rcases (h.2.2 _).mp hw' with he|he
    · left
      simpa only [sub_sub_cancel] using Y.tgt.lattice.sub_mem (h₂ he) diff
    · right
      have hh := Y.tgt.lattice.sub_mem (h₂ he) diff
      rw [show q • w-z-(q • w-w)=w-z by abel] at hh
      exact hh
  · have mem : ∀{x : ℂ}, x∈Y.tgt.lattice → x∈primary Y 1 :=
      fun hx => ⟨mult_period Y.cover hx,Y.tgt.lattice.toAddSubgroup.nsmul_mem hx _⟩
    rintro (hw|hw)
    · exact mem hw
    · simpa only [sub_add_cancel] using (primary Y 1).add_mem (mem hw) hz'

end DotsCurve.Center.Receiver.CM.Return
#print axioms DotsCurve.Center.Receiver.CM.Return.two_coset
#print axioms DotsCurve.Center.Receiver.CM.Return.TwoCoset.unique
#print axioms DotsCurve.Center.Receiver.CM.Return.read_factor
#print axioms DotsCurve.Center.Receiver.CM.Return.carry_two
end
/-! CP312. The returned discriminant detector itself, not an auxiliary
choice of the 2-level mark, has a multiplicative norm, a common inertial
cycle and the required Frobenius reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Return
open AstraSelmer G5.AstraFrob DotsCM.Analytic DotsCM.Analytic.Frame
open DotsCurve.Good DotsCurve.TameLine Velu InertDisk
open scoped Classical

variable {ι : AA →+* ℂ} {N q : ℕ} (T : Tables ι N)

theorem active_data {t : Plane 2} (ht : Active T t) (hu : ∀ r, Active T r → r=t) :
    (ab T t=0 ∨ ab T t=1 ∨ ab T t=T.bot.μ) ∧
      factor T=WD.kappa (ab T t) T.bot.μ := by
  have h := two_coset T ht hu
  have he : ∃ t, Active T t := ⟨t,ht⟩
  exact ⟨WD.half_values T.bot h.1 h.2.1 (on_point T t ht.2),
    by rw [factor,dite_eq_left he,hu he.choose he.choose_spec]⟩

theorem factor_ne (ho : ∃! t, Active T t) : factor T≠0 := by
  have h := read_factor T ho
  obtain ⟨t,ht,hu⟩ := ho
  have hy := two_coset T ht hu
  obtain ⟨U,c⟩ := WD.upper T.bot hy.1 hy.2.1
  have hU : U.lattice.toAddSubgroup=primary T 1 := by
    apply AddSubgroup.ext
    intro w
    rw [hy.2.2]
    change w∈U.lattice ↔ _
    simpa only [one_mul] using c.pre w
  intro hf
  apply div_ne_zero (WD.nonzero_period U) (WD.nonzero_period T.tgt)
  rw [hU,←h,hf,map_zero]

variable [Fact q.Prime] (hq : 2<q) (hn : ¬q∣N)

theorem factor_raised {t : Plane 2} (ht : Active T t) (hu : ∀ r, Active T r → r=t)
    (l : Option (ZMod q)) : factor (raised T hq hn l) =
      T.bot.ratio (direction (qray T.cover l)) (ab T t) := by
  have hy := carry_two T hq hn l (two_coset T ht hu)
  obtain ⟨D,he,hx⟩ := T.bot.actual_child (direction (qray T.cover l)) hq
  apply ι.injective
  rw [read_factor _ hy.unique,ratio,←he]
  exact (WD.detect D _ hy.1 hy.2.1 hy.2.2
    (hx _ hy.1 _ (on_point T t ht.2))).symm

theorem factor_norm (ho : ∃! t, Active T t) :
    (∏ l : Option (ZMod q), factor (raised T hq hn l))=(factor T)^(q+1) := by
  obtain ⟨t,ht,hu⟩ := ho
  have he := active_data T ht hu
  let e := Equiv.ofBijective _ (paired_directions T.cover hn)
  calc
    _ = ∏ l : Option (ZMod q), T.bot.ratio (e l) (ab T t) :=
      Finset.prod_congr rfl (fun l _ => factor_raised T hq hn ht hu l)
    _ = ∏ d : Option (ZMod q), T.bot.ratio d (ab T t) :=
      e.prod_comp (fun d => T.bot.ratio d (ab T t))
    _ = _ := by rw [he.2];exact T.bot.norm_ratio hq he.1

variable {k : Type} [Field k] {ρ : ZI →+* k} {χ : Quad ℚ} {σ : inertiaOver χ ρ}

theorem factor_frob [CharP k q] (ho : ∃! t, Active T t) (hw : Wave q σ T.bot) :
    ∃ v : k, v≠0 ∧ Sp ρ (factor T) v ∧
      ∀ l : Option (ZMod q), Sp ρ (factor (raised T hq hn l)) (v^q) := by
  obtain ⟨t,ht,hu⟩ := ho
  have h := active_data T ht hu
  obtain ⟨v,hv,ha,hb⟩ := T.bot.good_ratio hq h.1 hw
  exact ⟨v,hv,by rwa [h.2],fun l => by rw [factor_raised T hq hn ht hu];exact hb _⟩

theorem factor_cycle (ho : ∃! t, Active T t) (hw : Wave q σ T.bot) (l : Option (ZMod q)) :
    (∃ e : Fin (q+1) ≃ Option (ZMod q), ∀ i : Fin (q+1),
      (σ^i.val).val.val (factor (raised T hq hn l))=factor (raised T hq hn (e i))) ∧
    (σ^(q+1)).val.val (factor (raised T hq hn l))=factor (raised T hq hn l) := by
  obtain ⟨t,ht,hu⟩ := ho
  have h := active_data T ht hu
  let f := Equiv.ofBijective _ (paired_directions T.cover hn)
  obtain ⟨⟨e,he⟩,hf⟩ := T.bot.cyclic_ratio h.1 hw (f l)
  have hr (j : Option (ZMod q)) : factor (raised T hq hn j) =
      T.bot.ratio (f j) (ab T t) := factor_raised T hq hn ht hu j
  refine ⟨⟨e.trans f.symm,fun i => ?_⟩,by rw [hr]; exact hf⟩
  rw [hr,hr,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact he i

end DotsCurve.Center.Receiver.CM.Return
#print axioms DotsCurve.Center.Receiver.CM.Return.factor_raised
#print axioms DotsCurve.Center.Receiver.CM.Return.factor_ne
#print axioms DotsCurve.Center.Receiver.CM.Return.factor_norm
#print axioms DotsCurve.Center.Receiver.CM.Return.factor_frob
#print axioms DotsCurve.Center.Receiver.CM.Return.factor_cycle
end
/-! CP313. Matching successive old 2-isogenies over all q neighbours.
The q-planes are tied by the actual inclusions, so there is one common
permutation and no hidden independence assumption on two detector values. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Return
open AstraSelmer G5.AstraFrob DotsCM.Analytic DotsCM.Analytic.Frame
open Velu InertDisk
open scoped Classical

variable {ι : AA →+* ℂ} {N q : ℕ} (T Y : Tables ι N)

structure Adjacent : Prop where
  one : ∃! t, Active T t
  two : ∃! r, Active Y r
  eq : primary T 1=Y.tgt.lattice.toAddSubgroup

variable {T Y}

theorem Adjacent.analytic (h : Adjacent T Y) : ι (value T Y)=read T Y := by
  have ht := WD.nonzero_period T.tgt
  have hy := WD.nonzero_period Y.tgt
  rw [value,read,map_div₀,map_mul,map_pow,map_pow,map_ofNat,read_factor _ h.one,
    read_factor _ h.two,h.eq]
  field_simp

def Adjacent.tag (h : Adjacent T Y) := zed T h.one.exists.choose

theorem Adjacent.side (h : Adjacent T Y) : TwoCoset T h.tag := by
  obtain ⟨t,ht,hu⟩ := h.one
  exact two_coset T h.one.exists.choose_spec
    (fun r hr => (hu r hr).trans (hu _ h.one.exists.choose_spec).symm)

theorem Adjacent.cosets (h : Adjacent T Y) (w : ℂ) :
    w∈Y.tgt.lattice ↔ w∈T.tgt.lattice ∨ w-h.tag∈T.tgt.lattice := by
  change w∈Y.tgt.lattice.toAddSubgroup ↔ _
  rw [←h.eq]
  exact h.side.2.2 w

def Adjacent.bridge (h : Adjacent T Y) : DotsCM.Norm.Cover T.tgt Y.tgt (ZMod 2) where
  rep i := if i=0 then 0 else h.tag
  zero := by simp
  le _ hu := (h.cosets _).mpr (.inl hu)
  mem i := by
    rw [h.cosets]
    by_cases e : i=0
    · exact .inl (by simp [e])
    · exact .inr (by simp [e])
  add i j := by
    have ho : (1:ZMod 2)+1=0 := by decide
    have hi : ∀r:ZMod 2,r=0 ∨ r=1 := by decide
    rcases hi i with rfl|rfl <;> rcases hi j with rfl|rfl <;> simp [ho,h.side.2.1]
  sep i hi := by
    by_contra ne
    rw [ite_eq_right ne] at hi
    exact h.side.1 hi
  all w hw := by
    rcases (h.cosets w).mp hw with h₀|h₁
    · exact ⟨0,by simpa using h₀⟩
    · exact ⟨1,by simpa using h₁⟩

variable [Fact q.Prime] (hq : 2<q) (hn : ¬q∣N)

def index_q {n : ℕ} {L M : PeriodPair} (C : DotsCM.Norm.Cover L M (ZMod n))
    (hc : ¬q∣n) : Option (ZMod q) ≃ Option (ZMod q) :=
  Equiv.ofBijective _ (paired_directions C hc)

def Adjacent.matching (h : Adjacent T Y) (hq : 2<q) (hn : ¬q∣N) :=
  ((index_q T.cover hn).trans (index_q h.bridge (fun he => hq.not_ge
    (Nat.le_of_dvd (by decide) he)))).trans (index_q Y.cover hn).symm

theorem Adjacent.match_index (h : Adjacent T Y) (l : Option (ZMod q)) :
    direction (qray Y.cover (h.matching hq hn l)) =
      direction (qray h.bridge (direction (qray T.cover l))) := by
  have hc : ¬q∣2 := fun he => hq.not_ge (Nat.le_of_dvd (by decide) he)
  change index_q Y.cover hn ((index_q Y.cover hn).symm (index_q h.bridge hc
    (index_q T.cover hn l))) = _
  exact (index_q Y.cover hn).apply_symm_apply _

theorem Adjacent.above (h : Adjacent T Y) (l : Option (ZMod q)) :
    Adjacent (raised T hq hn l) (raised Y hq hn (h.matching hq hn l)) := by
  have ht := carry_two T hq hn l h.side
  obtain ⟨r,hr,hu⟩ := h.two
  refine ⟨ht.unique,(carry_two Y hq hn _ (two_coset Y hr hu)).unique,?_⟩
  let d := direction (qray T.cover l)
  have hc : ¬q∣2 := fun he => hq.not_ge (Nat.le_of_dvd (by decide) he)
  let C := across h.bridge T.bot Y.bot hc d
  apply AddSubgroup.ext
  intro w
  rw [ht.2.2]
  change (w∈(neighbour T.tgt d).lattice ∨ w-h.tag∈(neighbour T.tgt d).lattice) ↔
    w∈(neighbour Y.tgt (direction (qray Y.cover (h.matching hq hn l)))).lattice
  rw [h.match_index hq hn]
  have hr₁ : C.rep 1 = h.tag := by
    change (if (1:ZMod 2)=0 then (0:ℂ) else h.tag)=_
    rw [ite_eq_right one_ne_zero]
  constructor
  · rintro (hw|hw)
    · exact C.le hw
    · have hz := C.mem 1
      rw [hr₁] at hz
      simpa only [sub_add_cancel] using (neighbour Y.tgt
        (direction (qray h.bridge d))).lattice.add_mem (C.le hw) hz
  · intro hw
    obtain ⟨i,hi⟩ := C.all w hw
    rcases (show ∀r:ZMod 2,r=0 ∨ r=1 by decide) i with hi'|hi'
    · left; rwa [hi',C.zero,sub_zero] at hi
    · right; rwa [hi',hr₁] at hi

theorem Adjacent.norm (h : Adjacent T Y) :
    (∏ l : Option (ZMod q), value (raised T hq hn l)
      (raised Y hq hn (h.matching hq hn l)))=(value T Y)^(q+1) := by
  have hY : (∏ l : Option (ZMod q), factor (raised Y hq hn (h.matching hq hn l)))=
      (factor Y)^(q+1) :=
    ((h.matching hq hn).prod_comp (fun d => factor (raised Y hq hn d))).trans
      (factor_norm Y hq hn h.two)
  unfold value
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_option,ZMod.card,Finset.prod_pow,
    factor_norm T hq hn h.one,hY,div_pow,mul_pow]
  congr 1
  rw [←pow_mul,←pow_mul,Nat.mul_comm (q+1) 2]

end DotsCurve.Center.Receiver.CM.Return
#print axioms DotsCurve.Center.Receiver.CM.Return.Adjacent.analytic
#print axioms DotsCurve.Center.Receiver.CM.Return.Adjacent.match_index
#print axioms DotsCurve.Center.Receiver.CM.Return.Adjacent.above
#print axioms DotsCurve.Center.Receiver.CM.Return.Adjacent.norm
end
