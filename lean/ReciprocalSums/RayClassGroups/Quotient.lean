import ReciprocalSums.RayClassGroups.Max

/-!
# Every finite tame anticyclotomic two-group quotient

This argument does not assume the quotient is abelian or cyclic. The
relations are imposed in the absolute Galois group itself.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Subgroup
open scoped Classical

variable {H : Subgroup GI} {s : H} {r n : ℕ}

theorem signed_of_kills {χ : H →* Digit n} (hc : Continuous χ)
    (hs : χ s=Multiplicative.ofAdd 1) (hu : ∀ x ∈ relations H r, χ x=1) :
    Signed r s χ := by
  refine ⟨hc,hs,fun x hx => hu x (Or.inl hx),?_⟩
  intro u hup x y hxy
  have ht := hu (x*y) (Or.inr ⟨u,hup,x,y,hxy,rfl⟩)
  rw [map_mul] at ht
  exact (inv_eq_of_mul_eq_one_right ht).symm

theorem quotient_signed (ht : TestAt (relations H r) s)
    {N : Subgroup H} [N.Normal] (ho : IsOpen (N:Set H)) (hi : relations H r ⊆ N)
    (hc : N.index=2^n) :
    (∀ x : H ⧸ N, x∈zpowers (s : H ⧸ N)) ∧
    ∃ χ : H →* Digit n, Signed r s χ ∧ χ.ker=N := by
  have : N.FiniteIndex := ⟨hc.trans_ne (by positivity)⟩
  have hn : Nat.card (H ⧸ N)=2^n := hc
  have hp (x : H ⧸ N) : x^(2^n:ℕ)=1 := by
    rw [←hn]
    exact pow_card_eq_one'
  have hg := ht.generator ho hi (power_group hp)
  let e := (zmodMulEquivOfGenerator hg hn).symm
  let φ := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hk : φ.ker=N := by
    ext x
    change e (x : H ⧸ N)=1 ↔ _
    rw [←map_one e,e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff _
  refine ⟨hg,φ,signed_of_kills (continuous_of_open_subgroup _ ho hk.ge)
    (zmodMulEquivOfGenerator_symm_apply_generator hg hn) ?_,hk⟩
  exact fun _ hx => hk.ge (hi hx)

def ExactTame (H : Subgroup GI) (r : ℕ) (s : H) : Prop :=
  AtInertia r s.val ∧ TestAt (relations H r) s ∧
    ∀ n : ℕ, 0<n →
      ((∃! χ : H →* Digit n, Signed r s χ) ↔ 2^n∣r-1) ∧
      ((∃! N : Subgroup H, N.Normal ∧ IsOpen (N:Set H) ∧ relations H r ⊆ N ∧
        N.index=2^n) ↔ 2^n∣r-1)

theorem exact_tame [H.Normal] (ho : IsOpen (H:Set GI))
    (hp : r.Prime) (h2 : ¬r∣2) (hf : ∀ g : GI, AbsoluteFrob r g → g∈H)
    (hi : AtInertia r s.val) (ht : TestAt (relations H r) s)
    (h : ∀ n : ℕ, 0<n → 2^n∣r-1 → ∃ χ : H →* Digit n, Signed r s χ) :
    ExactTame H r s := by
  refine ⟨hi,ht,?_⟩
  intro n hn
  have hd (χ : H →* Digit n) (hχ : Signed r s χ) : 2^n∣r-1 :=
    divides_tame ht ho hχ.1 hχ.kills hχ.onto hp h2 hf hi
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨χ,hχ,_⟩
    exact hd χ hχ
  · intro hv
    obtain ⟨χ,hχ⟩ := h n hn hv
    exact ⟨χ,hχ,fun _ hφ => hφ.unique ht hχ⟩
  · rintro ⟨N,⟨hN,hoN,hrel,hc⟩,_⟩
    obtain ⟨ψ,hψ,_⟩ := (quotient_signed ht hoN hrel hc).2
    exact hd ψ hψ
  intro hv
  obtain ⟨χ,hχ⟩ := h n hn hv
  refine ⟨χ.ker,⟨inferInstance,?_,fun {x} hx => hχ.kills x hx,?_⟩,?_⟩
  · exact (isOpen_discrete ({1}:Set (Digit n))).preimage hχ.1
  · rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hχ.onto,Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
  rintro N ⟨hN,hoN,hrel,hc⟩
  obtain ⟨ψ,hψ,he⟩ := (quotient_signed ht hoN hrel hc).2
  rw [←he,hψ.unique ht hχ]

end ReciprocalSums.RayClassGroups
