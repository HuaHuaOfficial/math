import ReciprocalSums.LocalOperators.Transfer
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.GroupTheory.PGroup

/-! Odd elements can be put into the outside set without
requiring a preselected maximal pro-2 quotient. Their removal detects
a power-of-two splitting subgroup in every continuous residual class. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {G:Type} [Group G] [TopologicalSpace G]

def TopOdd (G:Type) [Group G] [TopologicalSpace G] : Set G :=
  {x | ∀U:OpenNormalSubgroup G, ∃d:ℕ,Odd d ∧ x^d∈U}

theorem odd_conj {x:G} (hx:x∈TopOdd G) (g:G) : g*x*g⁻¹∈TopOdd G := by
  intro U
  obtain ⟨d,hd,h⟩:=hx U
  refine ⟨d,hd,?_⟩
  rw [conj_pow]
  exact U.isNormal'.conj_mem _ h _

variable [IsTopologicalGroup G] [CompactSpace G]

theorem odd_limit (x:G) : ∃y∈TopOdd G, ∀ s∈𝓝 y, ∃ k:ℕ,x^((2:ℕ)^k)∈s := by
  let f:=fun k:ℕ=>x^((2:ℕ)^k)
  let V:=Ultrafilter.of (atTop:Filter ℕ)
  have hV:(V:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  let y:=(V.map f).lim
  have hy:Tendsto f V (𝓝 y):=(V.map f).le_nhds_lim
  refine ⟨y,?_,fun s hs=>Eventually.exists (show ∀ᶠ k in V, f k∈s from hy hs)⟩
  intro U
  let H:=U.toSubgroup
  have : Finite (G ⧸ H) := inferInstanceAs (Finite (G ⧸ U.toOpenSubgroup.toSubgroup))
  obtain ⟨e,d,hd,he⟩:=Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α:=G ⧸ H)).ne'
  refine ⟨d,hd,U.toOpenSubgroup.isClosed.mem_of_tendsto (hy.pow d) ?_⟩
  filter_upwards [(eventually_ge_atTop e).filter_mono hV] with k hk
  change (f k)^d ∈ H
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' H ((f k)^d)=1
  simp only [f,map_pow,←pow_mul]
  have hh:Nat.card (G ⧸ H) ∣ 2^k*d:=by
    rw [he]
    exact mul_dvd_mul (pow_dvd_pow 2 hk) (dvd_refl d)
  obtain ⟨m,hm⟩:=hh
  rw [hm,pow_mul,pow_card_eq_one',one_pow]

theorem finite_open_core (V:OpenSubgroup G) : Subgroup.FiniteIndex V.toSubgroup :=
  V.finiteIndex_of_finite_quotient

theorem odd_index (H:Subgroup G) [H.Normal] (hop:IsOpen (H:Set G))
    (hk:TopOdd G⊆H) : ∃e:ℕ,H.index=2^e := by
  have : H.FiniteIndex := finite_open_core ⟨H,hop⟩
  rw [Subgroup.index_eq_card]
  apply IsPGroup.iff_card.mp
  intro u
  obtain ⟨x,rfl⟩:=QuotientGroup.mk'_surjective H u
  obtain ⟨_,hy,h⟩:=odd_limit x
  obtain ⟨k,hk⟩:=h _ (hop.mem_nhds (hk hy))
  exact ⟨k,by rw [←map_pow];exact (QuotientGroup.eq_one_iff _).mpr hk⟩

/-- Only compact open subgroups are needed to test topological oddness. -/
theorem odd_nhds [ZeroDimensionalSpace G] {x:G} (hx:x∈TopOdd G)
    {P:G→Prop} (hp:∀ᶠ t in 𝓝 (1:G), P t) : ∃ d:ℕ,Odd d ∧ P (x^d) := by
  obtain ⟨U,hU,ho,hu⟩:=mem_nhds_iff.mp hp
  obtain ⟨H,hH⟩:=ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho hu
  obtain ⟨d,hd,h⟩:=hx H
  exact ⟨d,hd,hU (hH h)⟩

end ReciprocalSums.DescentCohomology.Repair
end

/-! Continuous relative binary cocycles vanish on an
open normal 2-power subgroup; splitting forms kill the added odd set. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Block Filter
open scoped Classical Topology
variable {G:Type} [Group G] [TopologicalSpace G]
  {W:Window G} {c:G→G→ZMod 2} (hc:Two W (1:Action G (ZMod 2)) c)

include hc in
theorem law (x y z:G) : c x y + c (x*y) z=c y z + c x (y*z) := hc.eqn x y z

include hc in
theorem open_split [IsTopologicalGroup G] [CompactSpace G] (hW:TopOdd G⊆W.outside) :
    ∃U:Subgroup G, IsOpen (U:Set G) ∧ U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧
      ∀s∈U,∀t,c s t=0 := by
  have h1:1∈TopOdd G:=fun U=>⟨1,odd_one,by rw [one_pow];exact U.one_mem⟩
  have c1 (t:G) : c 1 t=0:=(hc.inert _ (hW h1) t).1
  let V:Subgroup G:={
    carrier:={s|∀t,c s t=0}
    one_mem':=c1
    mul_mem':=by
      intro x y hx hy z
      have e:=law hc x y z
      rw [hx y,hx (y*z),hy z,zero_add,zero_add] at e
      exact e
    inv_mem':=by
      intro x hx t
      have e:=law hc x x⁻¹ t
      rw [hx x⁻¹,hx,zero_add,add_zero,mul_inv_cancel,c1] at e
      exact e.symm }
  have op:IsOpen {p:G×G|c p.1 p.2=0}:=by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    filter_upwards [hc.near p] with q he
    exact he.trans hp
  obtain ⟨B,L,hb,_,hB,hL,hBL⟩:=generalized_tube_lemma
    (isCompact_singleton (x:=(1:G))) (isCompact_univ (X:=G)) op
    (by rintro ⟨x,y⟩ ⟨hx,_⟩;change x=1 at hx;subst x;exact c1 y)
  have ho:IsOpen (V:Set G):=V.isOpen_of_mem_nhds (g:=1)
    (Filter.mem_of_superset (hb.mem_nhds (hB rfl)) fun x hx y=>
      hBL (show (x,y)∈B ×ˢ L from ⟨hx,hL trivial⟩))
  let H:OpenSubgroup G:=⟨V,ho⟩
  have : Subgroup.FiniteIndex V := finite_open_core H
  have hcore:IsOpen (V.normalCore:Set G):=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed H.isClosed)
  refine ⟨V.normalCore,hcore,inferInstance,odd_index _ hcore ?_,fun _ h=>V.normalCore_le h⟩
  exact fun _ hx y t=>(hc.inert _ (hW (odd_conj hx y)) t).1

theorem odd_split [IsTopologicalGroup G] [CompactSpace G] [ZeroDimensionalSpace G]
    {f:G→ZMod 2} (hf:Loc f) (h0:f 1=0)
    (ha:∀x∈TopOdd G,∀y,f (x*y)=f x+f y) {x:G} (hx:x∈TopOdd G) : f x=0:=by
  have hp (n:ℕ) : f (x^n)=n • f x:=by
    induction n with
    | zero => rw [pow_zero,zero_smul,h0]
    | succ n ih => rw [pow_succ',ha _ hx,ih,add_smul,one_smul,add_comm]
  obtain ⟨n,⟨k,hk⟩,h⟩:=odd_nhds hx (hf 1)
  have h2:(2:ℕ) • f x=0:=(by decide:∀x:ZMod 2,(2:ℕ) • x=0) _
  rw [hp,hk,add_smul,one_smul,mul_comm 2,mul_smul,h2,smul_zero,zero_add,h0] at h
  exact h

end ReciprocalSums.DescentCohomology.Repair
end
