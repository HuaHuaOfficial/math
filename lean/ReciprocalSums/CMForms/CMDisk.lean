import ReciprocalSums.CMForms.CMResidue
import ReciprocalSums.KummerTheory.Tower
import ReciprocalSums.Descent.ComplexMultiplication.CMTables

/-! One tame inertia element and one finite exclusion on the
actual two-ended dyadic disk. Changing the old odd conductors does
not change either the exclusion or the inertia element. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.InertDisk
open ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Selmer ReciprocalSums.Frobenius
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.CM.RealSlope
open Velu
open scoped Classical nonZeroDivisors

private theorem descend {L : PeriodPair} {G : AddSubgroup ℂ} {v w : ℂ}
    (hv : v≠0) (hs : scale v L.lattice.toAddSubgroup=G)
    (hm : ∀ z∈G, w*z∈G) (z : ℂ) (hz : z∈L.lattice) : w*z∈L.lattice := by
  rw [←hs] at hm
  obtain ⟨u,hu,he⟩ := hm (v*z) ⟨z,hz,rfl⟩
  change v*u=w*(v*z) at he
  rw [mul_left_comm w v z] at he
  rwa [←mul_left_cancel₀ hv he]

variable {R : Type} [CommRing R] {N p r l q : ℕ} {f : Form p N}
  {π : R →+* ZMod N} {o : Oriented R f} {δ : R →+* ℤ_[2]} {ι : AA →+* ℂ}

private theorem lift {G : AddSubgroup R} {n : ℕ}
    (h : ∀ x∈G, (n:R)*o.root*x∈G) :
    ∀ z∈G.map o.i.toAddMonoidHom, (n:ℂ)*f.w*z∈G.map o.i.toAddMonoidHom := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,h x hx,?_⟩
  change o.i ((n:R)*o.root*x)=(n:ℂ)*f.w*o.i x
  rw [map_mul,map_mul,map_natCast,o.at_root]

theorem simultaneous [Fact q.Prime] (hq : 2<q) (D : Fibre δ o l)
    (I : Ideal R) (t : (ZMod (2^(l+2)))ˣ)
    (T : Tables ι N) (hT : T.point=point π o (D.orbit I t)) :
    ReciprocalSums.ComplexMultiplication.Norm.Stable q f.w T.src ∧ ReciprocalSums.ComplexMultiplication.Norm.Stable q f.w T.tgt := by
  let e := 2^(l+2)
  have he : ¬q∣e := fun h => hq.not_ge
    (Nat.le_of_dvd (by decide : 0<2) ((Fact.out : q.Prime).dvd_of_dvd_pow h))
  have hG : ∀ x∈D.orbit I t, (e:R)*o.root*x∈D.orbit I t := by
    intro x hx
    refine (D.mem_left _ _).mpr ⟨I.mul_mem_left _ ((D.mem_left _ _).mp hx).1,?_⟩
    change D.l ((↑(2^(l+2):ℕ):R)*o.root*x)=_ * D.r ((↑(2^(l+2):ℕ):R)*o.root*x)
    rw [map_mul,map_mul D.l,map_natCast,ZMod.natCast_self,zero_mul,zero_mul,
      map_mul,map_mul D.r,map_natCast,ZMod.natCast_self,zero_mul,zero_mul,mul_zero]
  have hH : ∀ x∈level π (D.orbit I t), (e:R)*o.root*x∈level π (D.orbit I t) :=
    fun x hx => ⟨hG x hx.1,(RingHom.ker π).mul_mem_left _ hx.2⟩
  unfold Tables.point point at hT
  obtain ⟨v,hv,hL,hM⟩ := Quotient.exact hT
  exact ⟨⟨e,he,descend hv hL (lift hH)⟩,⟨e,he,descend hv hM (lift hG)⟩⟩

variable {k : Type} [Field k] {ρ : ZI →+* k} {χ : Quad ℚ}
  {L : PeriodPair} {a b : ℂ}

def Wave (q : ℕ) [Fact q.Prime] (σ : inertiaOver χ ρ) (A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b) : Prop :=
  OldAt ρ q A.μ ∧
    (∀ (d : Option (ZMod q)) (t : AA) (y : k), Sp ρ t y → Sp ρ (A.child d t) (y^q)) ∧
    ∀ d : Option (ZMod q), ∃ e : Fin (q+1) ≃ Option (ZMod q),
      (∀ (i : Fin (q+1)) (t : AA), (σ^i.val).val.val (A.child d t) =
        A.child (e i) ((σ^i.val).val.val t)) ∧
      ∀ t : AA, (σ^(q+1)).val.val (A.child d t) =
        A.child d ((σ^(q+1)).val.val t)

def Along (q : ℕ) [Fact q.Prime] (σ : inertiaOver χ ρ) (A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b) : Prop :=
  Wave q σ A ∧ ∀ M : PeriodPair, Relation.ReflTransGen (OldStep q) L M →
    ∃ B : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι M a b, Wave q σ B

theorem along [Fact q.Prime] [CharP k q] [IsAlgClosed k] {σ : inertiaOver χ ρ}
    (hq : 2<q) (hi : ¬IsSquare (-(p:ZMod q))) (hσ : Universal q (q+1) σ)
    (A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b) (hb : OldAt ρ q A.μ) (hs : ReciprocalSums.ComplexMultiplication.Norm.Stable q f.w L) :
    Along q σ A := by
  have aux {M : PeriodPair} (B : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι M a b) (hc : OldAt ρ q B.μ)
      (hu : ReciprocalSums.ComplexMultiplication.Norm.Stable q f.w M) : Wave q σ B := by
    obtain ⟨n,hn,hw⟩ := hu
    exact ⟨hc,B.coordinates hq hσ hc f.discr f.quadratic hw hi hn⟩
  refine ⟨aux A hb hs,?_⟩
  intro M hM
  obtain ⟨B,hB,h⟩ := old_path hq A hb hM
  exact ⟨B,aux B hB (h _ hs)⟩

open ReciprocalSums.QuadraticOrders
variable [IsDedekindDomain R] [CharZero R] [Ring.HasFiniteQuotients R]
    [Fintype (ClassGroup R)] [Algebra.IsQuadraticExtension ℤ R]
    [Module.Finite ℤ R] [Fact p.Prime] [NeZero N]

theorem actual_disk (S : DyadicAt p π) (hp : p%8=7) (hd : 2∣N)
    (D : Fibre δ o l) (B₀ : Reps R N r) (ι : AA →+* ℂ) :
    ∃ (T : Disk R l → Tables ι N) (B : ℕ), (∀ j, (T j).point=D.genuine π B₀ j) ∧
      2≤B ∧ p≤B ∧ N≤B ∧
      ∀ q : ℕ, B<q → ∀ [Fact q.Prime], ¬IsSquare (-(p:ZMod q)) →
      ∀ (k : Type) [Field k] [CharP k q] [IsAlgClosed k]
        (ρ : ZI →+* k) (χ : Quad ℚ), Cuts (-(p:ℚ)) χ →
      ∃ σ : inertiaOver χ ρ, Universal q (q+1) σ ∧
        ∀ j, Along q σ (T j).top ∧ Along q σ (T j).bot := by
  obtain ⟨T,ht,_⟩ := Velu.actual S hp hd D B₀ ι
  obtain ⟨b₁,h₁,hL⟩ := protect_all (fun i => (T i).top)
  obtain ⟨b₂,_,hM⟩ := protect_all (fun i => (T i).bot)
  refine ⟨T,b₁+b₂+p+N,ht,by omega,by omega,by omega,?_⟩
  intro q hq _ hi k _ _ _ ρ χ hχ
  have h₂ : 2<q := by omega
  have hcop : ¬q∣q+1 := fun he =>
    (show ¬q∣1 from fun h1 => (show 1<q by omega).not_ge (Nat.le_of_dvd Nat.one_pos h1))
      ((Nat.dvd_add_right (dvd_refl q)).mp he)
  obtain ⟨σ,hσ⟩ := choose_universal ρ (Fact.out : p.Prime).pos h₂ (by omega) hχ (Nat.succ_pos q) hcop
  refine ⟨σ,hσ,?_⟩
  intro j
  have H := simultaneous (π:=π) h₂ D (B₀.rep j.1).val j.2 (T j) (ht j)
  exact ⟨along h₂ hi hσ (T j).top (hL q (by omega) k ρ j).1 H.1,
    along h₂ hi hσ (T j).bot (hM q (by omega) k ρ j).1 H.2⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.InertDisk
