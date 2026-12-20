import ReciprocalSums.TateRepresentations.TateStrong

/-! A closed kernel in a profinite additive module can be
tested by open subgroups. If every sequence of entries in a family
vanishes after taking the limit and specializing, arbitrary *varying*
finite sums still vanish. No topology on the target field is used. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Evaluation
open Filter Topology
open scoped Classical
variable {I D : Type*} [AddCommGroup D] [TopologicalSpace D] [NonarchimedeanAddGroup D]

theorem closed_test {K : AddSubgroup D} (hK : IsClosed (K : Set D))
    {y : D} (hy : ∀ N : OpenAddSubgroup D, K ≤ N.toAddSubgroup → y ∈ N) : y ∈ K := by
  by_contra h
  have ho : ∀ᶠ z in 𝓝 (0:D), y-z ∉ K := by
    have f : Continuous (fun z : D => y-z) := by fun_prop
    exact f.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds (by simpa))
  obtain ⟨U,hU⟩ := NonarchimedeanAddGroup.is_nonarchimedean {z : D | y-z ∉ K} ho
  let N := K ⊔ U.toAddSubgroup
  have hn : IsOpen (N : Set D) := N.isOpen_of_mem_nhds
    (mem_of_superset (U.isOpen.mem_nhds (zero_mem U))
      (show (U:Set D) ⊆ N from fun _ hx => (le_sup_right : U.toAddSubgroup ≤ N) hx))
  have he : y ∈ N := hy ⟨N,hn⟩ le_sup_left
  obtain ⟨a,ha,b,hb,hab⟩ := AddSubgroup.mem_sup.mp he
  exact hU hb (by rwa [←hab,add_sub_cancel_right])

variable [CompactSpace D]

def atU (u : Ultrafilter I) (f : I → D) := (u.map f).lim

omit [NonarchimedeanAddGroup D] [AddCommGroup D] in
theorem toU (u : Ultrafilter I) (f : I → D) :
    Tendsto f (u : Filter I) (𝓝 (atU u f)) := by
  rw [Tendsto,←Ultrafilter.coe_map]
  exact Ultrafilter.le_nhds_lim _

omit [NonarchimedeanAddGroup D] [AddCommGroup D] in
theorem uniform_mem {α : Type*} [Nonempty α] {u : Ultrafilter I} {f : I → α → D}
    {S : Set D} (ho : IsOpen S) (h : ∀ a : I → α, atU u (fun i => f i (a i)) ∈ S) :
    ∀ᶠ i in (u:Filter I), ∀ a, f i a ∈ S := by
  by_contra hn
  have hn' := Ultrafilter.eventually_not.mpr hn
  let a (i : I) := Classical.epsilon fun b : α => f i b ∉ S
  have ha := (toU u (fun i => f i (a i))).eventually (ho.eventually_mem (h a))
  obtain ⟨i,hi,hi'⟩ := (ha.and hn').exists
  exact (Classical.epsilon_spec (not_forall.mp hi')) hi

theorem varying_sum {K : AddSubgroup D} (hK : IsClosed (K : Set D))
    {u : Ultrafilter I} {f : I → ℕ → D}
    (h : ∀ a : I → ℕ, atU u (fun i => f i (a i)) ∈ K)
    (n : I → ℕ) : atU u (fun i => ∑ r ∈ Finset.range (n i), f i r) ∈ K := by
  apply closed_test hK
  intro N hN
  have ht := uniform_mem (f:=f) (u:=u) N.isOpen (fun a => hN (h a))
  apply N.isClosed.mem_of_tendsto (toU u _)
  filter_upwards [ht] with i hi
  exact N.sum_mem fun r _ => hi r

end ReciprocalSums.EllipticCurves.Evaluation
