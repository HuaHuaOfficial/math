import ReciprocalSums.NumberFields.Gate
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
open G5.RootCompleteSieve G5.RootSubsetMoment
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 4 → Plane} {d : Fin 4 → ℕ}
variable {u v : Fin 4 → ℤ → ℝ}

variable {Q R : Finset ℕ} {g : Fin 4 → ℤ → Prop} {ρ V w : ℝ}
variable {Ω : Finset (Ideal (𝓞 E) × 𝓞 E)} {F₀ : ℕ → ℝ}

open G5.RootWeightedFibre G5.RootTransportMoment G5.RootNormEuler G5.RootActualFibre

variable {Z n : ℕ}

open ReciprocalSums.Diophantine.FiveTerm
variable {β : 𝓞 E} {x y : ℕ}

def rowBound (K : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) :=
  (∑ i : Fin 4, height (rows K e β i))+1

theorem row_le (K : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) (i : Fin 4) :
    height (rows K e β i) ≤ rowBound K e β :=
  Nat.le_succ_of_le (single_le_sum (f:= fun j => height (rows K e β j))
    (fun _ _ => Nat.zero_le _) (mem_univ i))

/-- The estimates before the gate are sufficient with one common physical scale
    and with no cell-dependent losses or divisor-dependent Cramér cutoffs. -/
theorem actual_control (hE : Module.finrank ℚ E = 2)
    (hl : RawLocal K N L A B C a b) (ht : Strict K t η)
    (ho : 0 < orient e β) (hβ : rootEq K β) (P q : ℕ) :
    ∀ᶠ X : ℕ in atTop,
    let D := rowBound K e β
    let H := (X:ℝ)/dilation K η e β
    let d := denoms A B e β
    let G := fixedGate d A L C a b (2*D*X) t η H
    tests D P q X → 0 < H ∧
      FourControl e (anchor β a b C) (region β L C a b t η H)
        (rows K e β) (fine d G X) (broad d G X (smallCut P X).primesLE) D X q P := by
  have hLC := Nat.mul_pos (Nat.pos_of_ne_zero hl.l0) (Nat.pos_of_ne_zero hl.c0)
  have hD : 1 ≤ rowBound K e β := Nat.succ_pos _
  filter_upwards [atom_units hD P,gate_transfer hD hLC 5 P,
    gate_transfer hD hLC (responseIndex 3 q) P,whole_scale ht ho hβ L C a b]
    with X hu hx hy hs
  dsimp only
  intro htests
  let H := (X:ℝ)/dilation K η e β
  let d := denoms A B e β
  have hunit := hu d A L C a b t η H
  refine ⟨hs.1,sep_rows hl.low ho,row_le K e β,(fun i k => (hunit i k).1),
    (fun i k => (hunit i k).2.1),(fun i k => (hunit i k).2.2),
    (fun α h => (hs.2 α h).1),?_,?_,?_,?_⟩
  · intro α hα
    apply reverse_support (A:=A) (B:=B) (X:=2*rowBound K e β*X) K hs.1 ho
    intro i
    by_contra hg
    simpa only [fine,broad,atom,ite_eq_right hg,ne_eq,not_true_eq_false,or_self] using hα i
  · intro α hα
    rw [anchor_norm hE hl ho hβ]
    exact (hs.2 α hα).2
  · exact fun i => hx htests.1 A a b t η H hs.1 d i (den_pos hl ho i)
  · exact fun i => hy htests.2 A a b t η H hs.1 d i (den_pos hl ho i)

end ReciprocalSums.PrimesInNumberFields
