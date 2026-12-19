import ReciprocalSums.Diophantine.EvaluationPower

/-! The approximation modulus for a limiting cochain can be
chosen uniformly for each varying argument. The resulting statement
works with continuous stagewise lifts and a cofinal speed chosen by
the caller. No topology on the specialized field is assumed. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Evaluation
open Filter Topology
open scoped Classical

variable {I G D k : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [AddCommGroup D] [TopologicalSpace D]
    [NonarchimedeanAddGroup D] [Field k]

theorem uniform_test (f : G → D) (hc : Continuous f)
    {W : Set D} (ho : IsOpen W) (hz : 0 ∈ W) :
    ∀ᶠ t in 𝓝 (1:G), ∀ a, f (a*t) - f a ∈ W := by
  let B := {u : G × G | f (u.2*u.1) - f u.2 ∉ W}
  have hb : IsClosed B := ho.isClosed_compl.preimage
    ((hc.comp (continuous_snd.mul continuous_fst)).sub (hc.comp continuous_snd))
  have h1 : (1:G) ∉ Prod.fst '' B := by
    rintro ⟨⟨t,a⟩,h,rfl⟩
    exact h (by simpa using hz)
  have he := (isClosedMap_fst_of_compactSpace B hb).isOpen_compl.mem_nhds h1
  filter_upwards [he] with t ht
  intro a
  by_contra h
  exact ht ⟨(t,a),h,rfl⟩

variable [CompactSpace D] [T2Space D] [FirstCountableTopology D]

theorem diagonal_test {u : Ultrafilter I} {ν : I → ℕ}
    (hν : Tendsto ν (u:Filter I) atTop) (f : I → G → D)
    (hc : ∀ i, Continuous (f i)) :
    ∃ Q : I → G → Prop, (∀ i, ∀ᶠ g in 𝓝 1, Q i g) ∧
      ∀ x y : I → G, (∀ i, Q i ((x i)⁻¹*y i)) →
        atU u (fun i => f i (y i)) = atU u (fun i => f i (x i)) := by
  obtain ⟨W,hW,hb⟩ := (nhds_basis_opens (0:D)).exists_antitone_subbasis
  let Q := fun (i : I) (g : G) => ∀ a, f i (a*g)-f i a ∈ W (ν i)
  refine ⟨Q,fun i => uniform_test _ (hc i) (hW _).2 (hW _).1,?_⟩
  intro x y hxy
  have ht : Tendsto (fun i => f i (y i) - f i (x i)) (u:Filter I) (𝓝 0) := by
    intro S hS
    obtain ⟨n,hn⟩ := hb.mem_iff.mp hS
    apply Filter.mem_map.mpr
    filter_upwards [hν.eventually (eventually_ge_atTop n)] with i hi
    apply hn
    apply hb.2 hi
    simpa only [mul_inv_cancel_left] using hxy i (x i)
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((toU u (fun i => f i (y i))).sub (toU u (fun i => f i (x i)))) ht)

end ReciprocalSums.EllipticCurves.Evaluation
