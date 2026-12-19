import ReciprocalSums.TateRepresentations.TateTraceLayer

/-! Compact lifting from successive trace-zero congruences.
The resulting group is the topological closure of the commutator
subgroup, not an enlargement by arbitrary elements of determinant one. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open Matrix IsLocalRing

variable {G : Type*} [Group G] {ρ : G →* T}

theorem comm_trivial {B : Type*} [CommMonoid B] (π : G →* B) :
    commutator G ≤ π.ker := by
  apply Subgroup.commutator_le.mpr
  intro g _ h _
  rw [MonoidHom.mem_ker,commutatorElement_def,_root_.mul_assoc (g*h),←_root_.mul_inv_rev]
  have hπ : π (g*h) = π (h*g) := by rw [map_mul,map_mul,mul_comm]
  rw [map_mul,hπ,←map_mul,mul_inv_cancel,map_one]

theorem det_comm {g : G} (h : g ∈ commutator G) : (ρ g).det=1 :=
  comm_trivial (Matrix.detMonoidHom.comp ρ) h

theorem ModFour.approx (h : ModFour ρ) (A : T) (hA : Near 2 A) (hd : A.det=1)
    (n : ℕ) : ∃ g ∈ commutator G, Near (n+2) (A*ρ g⁻¹) := by
  induction n with
  | zero => exact ⟨1,(commutator G).one_mem,by simpa using hA⟩
  | succ n ih =>
    obtain ⟨g,hg,X,hX⟩ := ih
    have ht : Layer (n+2) (A*ρ g⁻¹) (red X) := ⟨X,hX,rfl⟩
    have he : (A*ρ g⁻¹).det=1 := by
      rw [Matrix.det_mul,hd,det_comm ((commutator G).inv_mem hg),one_mul]
    obtain ⟨u,hu,hy⟩ := h.layers n _ (layer_trace ht (by omega) he)
    exact ⟨u*g,(commutator G).mul_mem hu hg,by
      rw [_root_.mul_inv_rev,map_mul,←Matrix.mul_assoc]
      exact improve ht hy⟩

theorem near_closed (n : ℕ) : IsClosed {A : T | Near n A} := by
  let _ : CompactSpace T := inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[2]))
  have hr : {A : T | Near n A} = Set.range (fun X : T => 1 + (2:ℤ_[2])^n • X) := by
    ext A
    exact exists_congr fun _ => eq_comm
  rw [hr]
  exact (isCompact_range (by fun_prop)).isClosed

theorem near_all {A : T} (h : ∀ n, Near (n+2) A) : A=1 := by
  apply Matrix.ext
  intro i j
  have hd : (A-1) i j ∈ ⨅ n : ℕ, (maximalIdeal ℤ_[2])^n := by
    apply Ideal.mem_iInf.mpr
    intro n
    rw [PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton,Nat.cast_ofNat]
    obtain ⟨X,hX⟩ := (h n).down.down
    rw [hX,add_sub_cancel_left]
    exact ⟨X i j,rfl⟩
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top',Ideal.mem_bot,
    Matrix.sub_apply,sub_eq_zero] at hd
  exact hd

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem ModFour.pure (h : ModFour ρ) (hc : Continuous ρ)
    (A : T) (hA : Near 2 A) (hd : A.det=1) :
    ∃ g ∈ (commutator G).topologicalClosure, ρ g=A := by
  let D := (commutator G).topologicalClosure
  let C (n : ℕ) := (D:Set G) ∩ {g : G | Near (n+2) (A*ρ g⁻¹)}
  have hn (n : ℕ) : (C n).Nonempty := by
    obtain ⟨g,hg,hr⟩ := h.approx A hA hd n
    exact ⟨g,subset_closure hg,hr⟩
  have hs (n : ℕ) : C (n+1) ⊆ C n := fun _ hx => ⟨hx.1,hx.2.down⟩
  have hf (n : ℕ) : IsClosed (C n) :=
    (commutator G).isClosed_topologicalClosure.inter
      ((near_closed (n+2)).preimage (show Continuous (fun g : G => A*ρ g⁻¹) by fun_prop))
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hs hn (hf 0).isCompact hf
  have hg' := Set.mem_iInter.mp hg
  have he := near_all (A:=A*ρ g⁻¹) (fun n => (hg' n).2)
  refine ⟨g,(hg' 0).1,?_⟩
  have hh := congrArg (fun X : T => X*ρ g) he
  simpa only [Matrix.mul_assoc,←map_mul,inv_mul_cancel,map_one,mul_one,one_mul] using hh.symm

end ReciprocalSums.EllipticCurves.TateImage
