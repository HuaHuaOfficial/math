import ReciprocalSums.SimultaneousPrimes.CrossPellStart
import ReciprocalSums.SimultaneousPrimes.CrossPellRead
import ReciprocalSums.PrimeSelection.CrossPSigns
import ReciprocalSums.SimultaneousPrimes.CrossFaces
import ReciprocalSums.ComplexMultiplication.CMJoint

/-! The central governing bit, all specified old local conditions and the
Pell opposition tests are read from a single Frobenius at a single prime. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.TameSymbols ReciprocalSums.Frobenius ReciprocalSums.Arithmetic.Twisted ReciprocalSums.Joint ReciprocalSums.SqrtTwo
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem Governs.opposite {a c : Mark} {h : Γ ℚ → Scalar}
    (hh : Governs a c h) (ha : Positive a) (hc : Positive c) (hp : StrongCross a c)
    (T : ℕ) (S : Finset ℕ) (hS : ∀q∈S, q.Prime ∧ ¬q∣2) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (g : Γ ℚ),
      CleanTwist T ℓ ∧ AbsoluteFrob ℓ g ∧ code a g=0 ∧ code c g=0 ∧
      h g=1 ∧ ReciprocalSums.CMCharacters.Selected ℓ S := by
  let T' := T + S.sup id
  have hT : T ≤ T' := Nat.le_add_right _ _
  have hB (q : ℕ) (hq : q∈S) : q ≤ T' :=
    (Finset.le_sup (f:=id) hq).trans (Nat.le_add_left _ _)
  have ho (q : ℕ) (hq : q∈S) : Odd q := by
    obtain ⟨hq',he⟩ := hS q hq
    apply hq'.odd_of_ne_two
    intro hq2
    exact he (hq2 ▸ dvd_refl _)
  let f : ↥(splitSet S) → ℕ := Subtype.val
  have hinj : Function.Injective f := Subtype.val_injective
  have hfp (i : ↥(splitSet S)) : (f i).Prime := (hS _ (split_mem.mp i.property).1).1
  have hf8 (i : ↥(splitSet S)) : f i%8=1 ∨ f i%8=7 := (split_mem.mp i.property).2
  have hfo (i : ↥(splitSet S)) : Odd (f i) := ho _ (split_mem.mp i.property).1
  choose d e hde using (fun i : ↥(splitSet S) => positive_rep (hfp i) (hf8 i))
  have hn (i : ↥(splitSet S)) := (hde i).1
  let χ : ↥(splitSet S) → ℤ := fun i => targetSign (f i)
  have hs (i : ↥(splitSet S)) : χ i=1 ∨ χ i= -1 := targetSign_cases (f i)
  have hm := odd_modulus T'
  have hM : 0 < oddModulus T' := by have := Nat.odd_iff.mp hm; omega
  obtain ⟨ρ,ζ,z,u,hP,hζ,hρ,hz,hρz,hu,hρu⟩ := Pell.initial hM f hinj hfp hfo d e χ hn hs
  obtain ⟨ℓ,hℓ,g,hl,h7,hdiv,hg,hga,hgc,hgh,hgz,hgu⟩ :=
    hh.frob_signs hp hm hζ hz hu hs ρ (ha.fixed hP) (hc.fixed hP) hρ hρz hρu T'
  have hd (q : ℕ) (hq : q∈S) : q∣ℓ+1 := (dvd_modulus (ho q hq) (hB q hq)).trans hdiv
  obtain ⟨x,y,hx,hy,h4,k4,hread⟩ := Pell.read_at h7 hfp hf8
    (fun i => (hB _ (split_mem.mp i.property).1).trans_lt hl)
    (fun i => hd _ (split_mem.mp i.property).1) hn
    (fun i => (hde i).2.1) (fun i => (hde i).2.2) hs hg hz hgz hu hgu
  refine ⟨ℓ,hℓ,g,⟨hT.trans_lt hl,h7,fun q _ hq => old_splitting h7 hdiv (hq.trans hT)⟩,
    hg,hga,hgc,hgh,x,y,hx,hy,h4,k4,?_⟩
  intro q hq
  refine ⟨(hS q hq).1,(hS q hq).2,(hB q hq).trans_lt hl,hd q hq,?_⟩
  intro t ht
  have : Fact q.Prime := ⟨(hS q hq).1⟩
  have hq' : q ∈ splitSet S := split_mem.mpr ⟨hq,split_of_root (ho q hq) ht⟩
  obtain ⟨hnz,he⟩ := hread ⟨q,hq'⟩ t ht
  exact ⟨hnz,he.trans (targetSign_spec (ho q hq) ht)⟩

end ReciprocalSums.CrossPrime.Govern
