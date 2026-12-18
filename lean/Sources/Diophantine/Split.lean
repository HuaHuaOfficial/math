import DotsSelmerExact

/-! Actual splitting at the divisible Mordell–Weil tensor term. The
splitting need not be canonical; its second projection is exactly the
forgetful map, and its restriction to the tensor term is specified. -/
noncomputable section
namespace DotsCurve
open AstraSelmer DotsCover
open scoped Classical

theorem split_tensor_sequence {G S A : Type} [AddCommGroup G] [AddGroup.FG G]
    [AddCommGroup S] [AddCommGroup A]
    (i : FreeTensor G →+ S) (q : S →+ A) (hi : Function.Injective i)
    (he : Function.Exact i q) (hq : Function.Surjective q) :
    ∃ e : S ≃+ ((Fin (Module.finrank ℤ G) → Dyadic) × A),
      (∀ x, (e x).2=q x) ∧ ∀ u, e (i u)=(tensorEquiv G u,0) := by
  let _ := dyadic_injective
  have extend (j : Fin (Module.finrank ℤ G)) :
      ∃ h : S →ₗ[ℤ] Dyadic, ∀ u, h (i u)=tensorEquiv G u j :=
    Module.Injective.out i.toIntLinearMap hi
      ((LinearMap.proj j).comp (tensorEquiv G).toLinearMap)
  choose p hp using extend
  let f : S →+ (Fin (Module.finrank ℤ G) → Dyadic) :=
    (LinearMap.pi p).toAddMonoidHom
  have hf (u : FreeTensor G) : f (i u)=tensorEquiv G u := funext fun j => hp j u
  let g := f.prod q
  have hg (u : FreeTensor G) : g (i u)=(tensorEquiv G u,0) :=
    Prod.ext (hf u) (he.apply_apply_eq_zero u)
  have inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hqx : q x=0 := congrArg Prod.snd hx
    obtain ⟨u,rfl⟩ := (he x).mp hqx
    have hu : tensorEquiv G u=0 := congrArg Prod.fst ((hg u).symm.trans hx)
    have heq : u=0 := (tensorEquiv G).injective (hu.trans (map_zero _).symm)
    rw [heq,map_zero]
  have surj : Function.Surjective g := by
    rintro ⟨v,y⟩
    obtain ⟨x,rfl⟩ := hq y
    obtain ⟨u,hu⟩ := (tensorEquiv G).surjective (v-f x)
    refine ⟨i u+x,?_⟩
    rw [map_add,hg,hu]
    exact Prod.ext (sub_add_cancel _ _) (zero_add _)
  exact ⟨AddEquiv.ofBijective g ⟨inj,surj⟩,fun _ => rfl,hg⟩

variable {m : ℚ}

theorem selmer_split (hm : m≠0) (hl : m≠1) [AddGroup.FG (Points m)] :
    ∃ e : SelInf m ≃+ ((Fin (Module.finrank ℤ (Points m)) → Dyadic) × ShaPrimary m),
      (∀ x, (e x).2=toShaPrimary m x) ∧
      ∀ u, e (inSelmer hm hl u)=(tensorEquiv (Points m) u,0) :=
  split_tensor_sequence _ _ (inSelmer_injective hm hl)
    (inSelmer_exact hm hl) (toShaPrimary_surjective hm hl)

theorem rank_corank_of_finite (hm : m≠0) (hl : m≠1) [AddGroup.FG (Points m)]
    (ha : Finite (ShaPrimary m)) : Corank (SelInf m) (Module.finrank ℤ (Points m)) := by
  obtain ⟨e,-⟩ := selmer_split hm hl
  exact ⟨ShaPrimary m,inferInstance,ha,⟨e.symm⟩⟩

theorem corank_positive_infinite {S : Type} [AddCommGroup S]
    {r : ℕ} (h : Corank S r) (hp : 0<r) : Infinite S := by
  obtain ⟨F,_,_,⟨e⟩⟩ := h
  let _ := dyadic_infinite
  let f := fun z : Dyadic => e ((fun _ => z),0)
  refine Infinite.of_injective f ?_
  intro x y he
  exact congrFun (congrArg Prod.fst (e.injective he)) ⟨0,hp⟩

theorem corank_unique_low {S : Type} [AddCommGroup S]
    (h : ∀ r, Corank S r → r≤1) {r s : ℕ} (hr : Corank S r) (hs : Corank S s) : r=s := by
  have er : r=0 ↔ Finite S := by
    refine ⟨fun he => finite_iff_corank_zero.mpr (he ▸ hr),fun hf => ?_⟩
    exact Nat.eq_zero_of_not_pos (fun hp => (corank_positive_infinite hr hp).not_finite hf)
  have es : s=0 ↔ Finite S := by
    refine ⟨fun he => finite_iff_corank_zero.mpr (he ▸ hs),fun hf => ?_⟩
    exact Nat.eq_zero_of_not_pos (fun hp => (corank_positive_infinite hs hp).not_finite hf)
  by_cases hr0 : r=0
  · exact hr0.trans (es.mpr (er.mp hr0)).symm
  have hs0 : s≠0 := fun he => hr0 (er.mpr (es.mp he))
  exact (le_antisymm (h r hr) (Nat.pos_of_ne_zero hr0)).trans
    (le_antisymm (h s hs) (Nat.pos_of_ne_zero hs0)).symm

end DotsCurve
#print axioms DotsCurve.split_tensor_sequence
#print axioms DotsCurve.selmer_split
#print axioms DotsCurve.rank_corank_of_finite
#print axioms DotsCurve.corank_unique_low
