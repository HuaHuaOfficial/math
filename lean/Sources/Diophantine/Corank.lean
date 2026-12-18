import DotsCotype

/-! Corank in the ordinary finite-cotype sense:
S ≃ (ℚ₂/ℤ₂)^r × F, F a finite group. No decomposition theorem is
assumed; the decomposition and the bound for every such r are proved. -/
namespace DotsCurve
open DotsCover
variable {S : Type} [AddCommGroup S]

noncomputable def digit (b : Bool) : Dyadic := if b then halfClass else 0

theorem digit_inj : Function.Injective digit := by
  intro x y h
  cases x <;> cases y <;> simp [digit,halfClass_nonzero,Ne.symm halfClass_nonzero] at h ⊢

theorem digit_exists (x : Dyadic) (hx : (2:ℕ) • x=0) : ∃ b, digit b=x := by
  rcases dyadic_two_unique x hx with h|h
  · exact ⟨false,h.symm⟩
  · exact ⟨true,h.symm⟩

noncomputable def digits (r : ℕ) (x : Fin r → Bool) : (byTwo (Fin r → Dyadic)).ker :=
  ⟨fun i => digit (x i),by
    change (2:ℕ) • (fun i => digit (x i))=0
    rw [two_smul]
    funext i
    change digit (x i)+digit (x i)=0
    cases x i <;> simp [digit,halfClass_twice]⟩

theorem digits_bijective (r : ℕ) : Function.Bijective (digits r) := by
  constructor
  · intro x y h
    funext i
    exact digit_inj (congrArg (fun z : (byTwo (Fin r → Dyadic)).ker => z.val i) h)
  intro z
  have he : (2:ℕ) • z.val=0 := z.property
  have h (i : Fin r) : ∃ b, digit b=z.val i := digit_exists _ (congrFun he i)
  choose x hx using h
  exact ⟨x,Subtype.ext (funext hx)⟩

theorem dyadic_power_card (r : ℕ) :
    Nat.card (byTwo (Fin r → Dyadic)).ker=2^r := by
  rw [← Nat.card_eq_of_bijective (digits r) (digits_bijective r)]
  simp

def Corank (S : Type) [AddCommGroup S] (r : ℕ) : Prop :=
  ∃ (F : Type) (_ : AddCommGroup F), Finite F ∧ Nonempty (((Fin r → Dyadic) × F) ≃+ S)

theorem corank_bound [Finite (byTwo S).ker] (h2 : Nat.card (byTwo S).ker≤2)
    {r : ℕ} (h : Corank S r) : r≤1 := by
  obtain ⟨F,_,_,⟨e⟩⟩ := h
  let f : (byTwo (Fin r → Dyadic)).ker → (byTwo S).ker := fun u =>
    ⟨e (u.val,0),by
      change (2:ℕ) • e (u.val,0)=0
      have hu : (2:ℕ) • u.val=0 := u.property
      rw [← map_nsmul,Prod.smul_mk,hu,smul_zero]
      exact map_zero e⟩
  have hf : Function.Injective f := by
    intro u v he
    have hx : (u.val,(0:F))=(v.val,0) :=
      e.injective (congrArg (fun z : (byTwo S).ker => z.val) he)
    exact Subtype.ext (congrArg Prod.fst hx)
  have hz := (Nat.card_le_card_of_injective _ hf).trans h2
  rw [dyadic_power_card] at hz
  by_contra! hn
  have h4 : (2:ℕ)^2≤2^r := Nat.pow_le_pow_right (by decide) hn
  omega

theorem cotype_exists [Finite (byTwo S).ker]
    (hp : TwoPrimary S) (h2 : Nat.card (byTwo S).ker≤2) : ∃ r, Corank S r := by
  rcases dyadic_dichotomy hp h2 with h|h
  · let g : (Fin 0 → Dyadic) × S ≃+ S :=
      { toFun := Prod.snd
        invFun := fun y => (0,y)
        left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    exact ⟨0,S,inferInstance,h,⟨g⟩⟩
  obtain ⟨e⟩ := h
  let g : ((Fin 1 → Dyadic) × ZMod 1) ≃+ Dyadic :=
    { toFun := fun x => x.1 0
      invFun := fun y => (fun _ => y,0)
      left_inv := fun x => Prod.ext
        (funext fun i => congrArg x.1 (Subsingleton.elim 0 i)) (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨1,ZMod 1,inferInstance,inferInstance,⟨g.trans e.symm⟩⟩

theorem finite_iff_corank_zero : Finite S ↔ Corank S 0 := by
  constructor
  · intro h
    let g : (Fin 0 → Dyadic) × S ≃+ S :=
      { toFun := Prod.snd
        invFun := fun y => (0,y)
        left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    exact ⟨S,inferInstance,h,⟨g⟩⟩
  rintro ⟨F,_,hf,⟨g⟩⟩
  exact Finite.of_surjective g g.surjective

variable {m : ℚ} {hm : m≠0} {hl : m≠1}

theorem low_corank [Finite (Classes m)] (h8 : Nat.card (Classes m)≤8)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    (hp : TwoPrimary S) (f : LocalClasses m hm hl →+ S)
    (hk : (torsionKummer hm hl).range≤f.ker) (hr : f.range=(byTwo S).ker) :
    (∃ r, Corank S r) ∧ ∀ r, Corank S r → r≤1 := by
  obtain ⟨hf,h2⟩ := control_at_two h8 hms hls f hk hr
  exact ⟨cotype_exists hp h2,fun _ => corank_bound h2⟩

theorem sample_low_corank {K : ℕ} {ε : ℚ} (s : Sample K ε m)
    (hp : TwoPrimary S) (f : LocalClasses m hm hl →+ S)
    (hk : (torsionKummer hm hl).range≤f.ker) (hr : f.range=(byTwo S).ker) :
    (∃ r, Corank S r) ∧ ∀ r, Corank S r → r≤1 := by
  obtain ⟨-,-,-,hms,hls,-,-,hf,h8,-⟩ := s.gates
  exact low_corank h8.le hms hls hp f hk hr

end DotsCurve
#print axioms DotsCurve.dyadic_power_card
#print axioms DotsCurve.corank_bound
#print axioms DotsCurve.cotype_exists
#print axioms DotsCurve.finite_iff_corank_zero
#print axioms DotsCurve.low_corank
#print axioms DotsCurve.sample_low_corank
