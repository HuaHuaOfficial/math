import ReciprocalSums.KummerTheory.New
import ReciprocalSums.KummerTheory.Fixed

/-! Actual old towers of marked lattices, no nodewise list of bad
places. Each inclusion has an odd annihilator prime to q; both clean
coordinates and the inert multiplication condition propagate. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.CM.RealSlope ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.Diophantine.Division ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Center.Receiver
open scoped Classical

variable {L M : PeriodPair} {a b ω : ℂ} {ι : AA →+* ℂ} {q N : ℕ}
  {k : Type} [Field k] [CharP k q] {ρ : ZI →+* k}

def OldStep (q : ℕ) (L M : PeriodPair) : Prop :=
  L.lattice ≤ M.lattice ∧ ∃ N : ℕ, Odd N ∧ ¬q ∣ N ∧
    ∀ u : M.lattice, N • (u:ℂ) ∈ L.lattice

def Stable (q : ℕ) (ω : ℂ) (L : PeriodPair) : Prop :=
  ∃ n : ℕ, ¬q ∣ n ∧ ∀ z ∈ L.lattice, (n:ℂ)*ω*z ∈ L.lattice

theorem stable_level [Fact q.Prime] (hq : 2 < q) (hN : ¬q ∣ N) (r : ℕ)
    (h : ∀ z ∈ L.lattice, ((2^r*N:ℕ):ℂ)*ω*z ∈ L.lattice) : Stable q ω L := by
  have hp : q.Prime := Fact.out
  refine ⟨2^r*N,?_,h⟩
  intro he
  exact hq.not_ge (Nat.le_of_dvd (by decide)
    (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp he).resolve_right hN)))

theorem OldStep.half (h : OldStep q L M) {z : ℂ} (hz : z+z ∈ L.lattice)
    (hm : z ∈ M.lattice) : z ∈ L.lattice := by
  obtain ⟨_,N,ho,_,ht⟩ := h
  have he : N • z ∈ L.lattice := ht ⟨z,hm⟩
  obtain ⟨d,hd⟩ := ho
  rw [hd,add_smul,one_smul,mul_comm 2 d,mul_smul,two_smul] at he
  convert L.lattice.sub_mem he (L.lattice.toAddSubgroup.nsmul_mem hz d) using 1
  abel

theorem OldStep.mark (h : OldStep q L M) (D : Mark L a b) :
    Nonempty (Mark M a b) := by
  have ha : a ∉ M.lattice := fun he => D.ha (h.half D.ta he)
  have hb : b ∉ M.lattice := fun he => D.hb (h.half D.tb he)
  refine Mark.exists_of_periods ha hb (h.1 D.ta) (h.1 D.tb) ?_
  intro he
  apply D.hd
  apply (WP.nequiv L D.hb D.ha).mpr
  rcases (WP.nequiv M hb ha).mp he with hd|hs
  · refine Or.inl (h.half ?_ hd)
    convert L.lattice.sub_mem D.tb D.ta using 1
    abel
  · refine Or.inr (h.half ?_ hs)
    convert L.lattice.add_mem D.tb D.ta using 1
    abel

theorem OldStep.stable [Fact q.Prime] (h : OldStep q L M)
    (hs : Stable q ω L) : Stable q ω M := by
  obtain ⟨hle,N,_,hN,hk⟩ := h
  obtain ⟨n,hn,hw⟩ := hs
  refine ⟨n*N,fun e => ((Fact.out : q.Prime).dvd_mul.mp e).elim hn hN,?_⟩
  intro z hz
  rw [show ((n*N:ℕ):ℂ)*ω*z=(n:ℂ)*ω*(N • z) by rw [Nat.cast_mul,nsmul_eq_mul];ring]
  exact hle (hw _ (hk ⟨z,hz⟩))

theorem Cover.old_push {J : Type*} [AddCommGroup J] [Fintype J]
    (C : Cover L M J) (A : Frame ι L a b) (D : Mark M a b)
    (ho : Odd N) (ht : ∀ i : J, N • i = 0) (hn : ¬q ∣ N) (hq : 2 < q)
    (h : OldAt ρ q A.μ) :
    let v := fun j => xc (C.kernel A.D ι A.eq ho.pos ht j)
    let l := push A.μ A.μ v
    ι l = WP.lam M a b ∧ OldAt ρ q l := by
  let _ : Fact q.Prime := ⟨CharP.char_is_prime_of_two_le k q hq.le⟩
  let j := C.kernel A.D ι A.eq ho.pos ht
  let v := fun i => xc (j i)
  have hc : ι (push A.μ A.μ v) = WP.lam M a b ∧
      Clean ρ (push A.μ A.μ v) := C.propagate A ho ht hq h.1 hn D
  refine ⟨hc.1,old_of_clean hq hc.2 ?_⟩
  intro g hg
  obtain ⟨hμ,hf⟩ := h.2 g hg
  have hv (i : J) (_ : i ≠ 0) : g (v i) = v ((Equiv.refl J) i) := by
    have hi : N • j i = 0 := by rw [←map_nsmul,ht,map_zero]
    exact (galois_x hμ (j i)).trans (congrArg xc (hf N hn (j i) hi))
  exact (galois_push (v:=v) (v':=v) hμ (Equiv.refl J) rfl hv A.μ).trans
    (congrArg (fun t => push A.μ t v) hμ)

theorem OldStep.advance (h : OldStep q L M) (hq : 2 < q)
    (A : Frame ι L a b) (hb : OldAt ρ q A.μ) :
    ∃ D : Frame ι M a b, OldAt ρ q D.μ := by
  obtain ⟨D⟩ := h.mark A.D
  obtain ⟨hle,N,ho,hn,hk⟩ := h
  obtain ⟨J,inst,fin,hJ,⟨C⟩⟩ := finite_cover A hle ho.pos hk
  let := Fintype.ofFinite J
  obtain ⟨he,hy⟩ := C.old_push A D ho hJ hn hq hb
  exact ⟨⟨D,_,he⟩,hy⟩

theorem old_path (hq : 2 < q) (A : Frame ι L a b) (hb : OldAt ρ q A.μ)
    (p : Relation.ReflTransGen (OldStep q) L M) :
    ∃ D : Frame ι M a b, OldAt ρ q D.μ ∧ ∀ ω : ℂ, Stable q ω L → Stable q ω M := by
  let _ : Fact q.Prime := ⟨CharP.char_is_prime_of_two_le k q hq.le⟩
  induction p with
  | refl => exact ⟨A,hb,fun _ h => h⟩
  | tail _ step ih =>
    obtain ⟨U,hU,hω⟩ := ih
    obtain ⟨D,hD⟩ := step.advance hq U hU
    exact ⟨D,hD,fun w h => step.stable (hω w h)⟩

/-- An already marked target, if given, need not have chosen our y-sign. -/
theorem old_identify (hq : 2 < q) (A : Frame ι L a b) (hb : OldAt ρ q A.μ)
    (p : Relation.ReflTransGen (OldStep q) L M) (D : Frame ι M a b) :
    OldAt ρ q D.μ := by
  obtain ⟨B,hB,_⟩ := old_path hq A hb p
  rw [show D.μ = B.μ from ι.injective (D.eq.trans B.eq.symm)]
  exact hB

variable {W : Type} {P : W → PeriodPair} {a₀ b₀ : W → ℂ}
  {T : ∀ i, Frame ι (P i) (a₀ i) (b₀ i)} {B : ℕ}

theorem frame_old (hB : 2 ≤ B) (h : ProtectedAll T B) (hq : B < q)
    (ρ : ZI →+* k) (i : W) (p : Relation.ReflTransGen (OldStep q) (P i) M) :
    ∃ D : Frame ι M (a₀ i) (b₀ i), OldAt ρ q D.μ ∧
      ∀ ω : ℂ, Stable q ω (P i) → Stable q ω M :=
  old_path (lt_of_le_of_lt hB hq) (T i) (h q hq k ρ i).1 p

/-- Source family first. The same exclusion is valid for arbitrarily long old
paths, with no preselection of their vertices, length or degrees. -/
theorem family_old [Fintype W] (T : ∀ i, Frame ι (P i) (a₀ i) (b₀ i)) :
    ∃ B : ℕ, 2 ≤ B ∧ ProtectedAll T B ∧ ∀ q : ℕ, B < q →
      ∀ (k : Type) [Field k] [CharP k q] (ρ : ZI →+* k) (i : W) (M : PeriodPair),
        Relation.ReflTransGen (OldStep q) (P i) M →
        ∃ D : Frame ι M (a₀ i) (b₀ i), OldAt ρ q D.μ ∧
          ∀ ω : ℂ, Stable q ω (P i) → Stable q ω M := by
  obtain ⟨B,hB,h⟩ := protect_all T
  exact ⟨B,hB,h,fun _ hq _ _ _ ρ i _ p => frame_old hB h hq ρ i p⟩

theorem old_to_new [IsAlgClosed k] (hB : 2 ≤ B) (h : ProtectedAll T B) (hq : B < q)
    (ρ : ZI →+* k) (i : W) (path : Relation.ReflTransGen (OldStep q) (P i) M)
    {p u c d : ℕ} (he : d^2+p=4*u*c) (hw : ω^2+(d:ℂ)*ω+(u:ℂ)*c=0)
    (hs : Stable q ω (P i)) (hi : ¬IsSquare (-(p:ZMod q))) :
    ∃ D : Frame ι M (a₀ i) (b₀ i), OldAt ρ q D.μ ∧
      ∀ Q : Points D.μ, Q ≠ 0 → q • Q = 0 →
        Fixed ρ q Q ∧ (xc Q ≠ 0 ∧ Sp ρ (xc Q)⁻¹ 0) ∧
          UnitAt ρ ((xc Q)⁻¹ ^ ((q^2-1)/2) / (q:AA)) := by
  have h₂ := lt_of_le_of_lt hB hq
  let _ : Fact q.Prime := ⟨CharP.char_is_prime_of_two_le k q h₂.le⟩
  obtain ⟨D,hD,hω⟩ := frame_old hB h hq ρ i path
  obtain ⟨n,hn,hL⟩ := hω ω hs
  exact ⟨D,hD,fun Q hz ht => ⟨D.fixed_slope h₂ hD.1 he hw hL hi hn Q hz ht,
    D.q_value h₂ hD.1 he hw hL hi hn Q hz ht⟩⟩

end ReciprocalSums.ComplexMultiplication.Norm
