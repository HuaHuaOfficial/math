import ReciprocalSums.KummerTheory.Signed
import ReciprocalSums.CMForms.CMCartSquare

/-! One signed sheet on each side of an old N-cover.
All old levels are transported in the same q+1 cycle, with its initial
line specified. The two choices of signed sheets precede the choice
of the inertia element; no ordering from a second orbit is used. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
open ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Frame
open ReciprocalSums.ComplexMultiplication.Norm (Cover)
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.EllipticCurves.CM.RealSlope
open scoped Classical

variable {L M : PeriodPair} {a b d e : ℂ} {ι : AA →+* ℂ}
  {A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b} {D : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι M d e}
  {k : Type} [Field k] {ρ : ZI →+* k} {p N q : ℕ} [Fact q.Prime]

/-- The old n-plane really is the full n-plane of the child. -/
theorem push_old (C : Cover L M (ZMod q)) {n : ℕ} [NeZero n] (hn : ¬q∣n) :
    Function.Bijective (push (inc C) n) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro x y h
  have hx : q • x=q • y := by rw [←(push_pull C x).1,←(push_pull C y).1,h]
  let w := ZMod.unitOfCoprime q ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr hn)
  have cancel (x y : ZMod n) (he : q • x=q • y) : x=y := by
    have hw : (w:ZMod n)*x=(w:ZMod n)*y := by
      simpa only [w,ZMod.coe_unitOfCoprime,nsmul_eq_mul] using he
    calc
      x = (↑w⁻¹:ZMod n)*((w:ZMod n)*x) := (w.inv_mul_cancel_left x).symm
      _ = (↑w⁻¹:ZMod n)*((w:ZMod n)*y) := by rw [hw]
      _ = y := w.inv_mul_cancel_left y
  exact Prod.ext (cancel x.1 y.1 (congrArg Prod.fst hx))
    (cancel x.2 y.2 (congrArg Prod.snd hx))

variable [CharP k q]

structure Rays (ρ : ZI →+* k) (q : ℕ) [Fact q.Prime] [CharP k q]
    (A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b) where
  B : ∀ l : Option (ZMod q), ReciprocalSums.ComplexMultiplication.Analytic.Frame ι (neighbour L l) a b
  value : ∀ l, (B l).μ=A.child l A.μ
  signed : ∀ l, Signed ρ q A (B l) (A.coverRay l)

theorem rays [IsAlgClosed k] (hq : 2<q) {f : Form p N}
    (hi : ¬IsSquare (-(p:ZMod q))) (hA : OldAt ρ q A.μ)
    (hu : ReciprocalSums.ComplexMultiplication.Norm.Stable q f.w L) : Nonempty (Rays ρ q A) := by
  obtain ⟨n,hn,hw⟩ := hu
  choose B hb hs using signed_cm hq A hA.1 f.discr f.quadratic hw hi hn
  exact ⟨B,hb,hs⟩

def Rays.Move (S : Rays ρ q A) (g : GI) (i j : Option (ZMod q)) : Prop :=
  ∃ h : g (S.B i).μ=(S.B j).μ, ∀ t : grid L, PrimeGrid q t →
     onPoints g.toRingHom (m:=(S.B i).μ) (n:=(S.B j).μ) h
       ((S.B i).D.table ι (S.B i).eq (forward (A.coverRay i) t))=
       (S.B j).D.table ι (S.B j).eq (forward (A.coverRay j) t)

theorem Rays.move (S : Rays ρ q A) (hq : 2<q) {g : GI} (hg : Inertia ρ g)
    (ha : g A.μ=A.μ) {i j : Option (ZMod q)} (u : (ZMod q)ˣ)
    (he : onPoints g.toRingHom (m:=A.μ) (n:=A.μ) ha (A.axis i 1)=A.axis j (u:ZMod q)) :
    S.Move g i j := by
  have hm : g (S.B i).μ=(S.B j).μ := by
    rw [S.value,S.value,child,child,ReciprocalSums.ComplexMultiplication.Norm.galois_line ha (A.axis i) (A.axis j) u he,ha]
  exact ⟨hm,Signed.inertia (S.signed i) (S.signed j) hq hg hm⟩

theorem Rays.Move.entry {S : Rays ρ q A} {g : GI} {i j : Option (ZMod q)}
    (h : S.Move g i j) {n : ℕ} [NeZero n] (hn : ¬q∣n) (t : Plane n) :
    onPoints g.toRingHom (m:=(S.B i).μ) (n:=(S.B j).μ) h.choose
      ((S.B i).entry n (push (inc (A.coverRay i)) n t))=
      (S.B j).entry n (push (inc (A.coverRay j)) n t) := by
  rw [push_entry,push_entry]
  exact h.choose_spec _ ⟨n,hn,(A.D.order ι A.eq (divide L n (pick L n t)) n).mp (A.torsion t)⟩

def Both (C : Cover L M (ZMod N)) (S : Rays ρ q A) (T : Rays ρ q D)
    (g : GI) (i j : Option (ZMod q)) : Prop :=
  S.Move g i j ∧ T.Move g (direction (qray C i)) (direction (qray C j))

def Orbit (C : Cover L M (ZMod N)) (S : Rays ρ q A) (T : Rays ρ q D)
    {χ : Quad ℚ} (σ : inertiaOver χ ρ) : Prop :=
  Function.Bijective (fun i : Option (ZMod q) => direction (qray C i)) ∧
    ∀ l : Option (ZMod q), ∃ e : Fin (q+1) ≃ Option (ZMod q), e 0=l ∧
      (∀ i : Fin (q+1), Both C S T (σ^i.val).val.val l (e i)) ∧
      Both C S T (σ^(q+1)).val.val l l

variable [IsAlgClosed k] [NeZero N]

theorem synchronize (C : Cover L M (ZMod N)) (S : Rays ρ q A) (T : Rays ρ q D)
    {f : Form p N} (hq : 2<q) (hn : ¬q∣N) (hi : ¬IsSquare (-(p:ZMod q)))
    (hA : OldAt ρ q A.μ) (hD : OldAt ρ q D.μ)
    (hu : ReciprocalSums.ComplexMultiplication.Norm.Stable q f.w L) {χ : Quad ℚ} {σ : inertiaOver χ ρ}
    (hσ : Universal q (q+1) σ) : Orbit C S T σ := by
  obtain ⟨n,hn',hw⟩ := hu
  have ha (g : inertiaOver χ ρ) : g.val.val A.μ=A.μ := (hA.2 g.val.val g.property).choose
  have hd (g : inertiaOver χ ρ) : g.val.val D.μ=D.μ := (hD.2 g.val.val g.property).choose
  refine ⟨paired_directions C hn,?_⟩
  intro l
  let G := fun g : inertiaOver χ ρ =>
    pointHom g.val.val.toRingHom (m:=A.μ) (n:=A.μ) (ha g)
  have transit (g : inertiaOver χ ρ) (m : Option (ZMod q)) (u : (ZMod q)ˣ)
      (he : G g (A.axis l 1)=A.axis m (u:ZMod q)) : Both C S T g.val.val l m := by
    obtain ⟨v,hv⟩ := paired_axes C A D hq hn hA hD g.property (ha g) (hd g) l m u he
    exact ⟨S.move hq g.property (ha g) u he,T.move hq g.property (hd g) v hv⟩
  obtain ⟨⟨e,hy⟩,⟨w,hw'⟩⟩ := A.cycles hq hσ ha hA.1 f.discr f.quadratic hw hi hn'
    (A.axis l 1) (A.axis_nonzero _ one_ne_zero) (A.torsion _)
  refine ⟨e,?_,?_,?_⟩
  · obtain ⟨v,hv⟩ := hy 0
    change G (σ^0) (A.axis l 1)=A.entry q (ReciprocalSums.ComplexMultiplication.Analytic.ray q (e 0) v) at hv
    have he : G 1 (A.axis l 1)=A.axis l 1 := by cases A.axis l 1 <;> rfl
    rw [pow_zero,he] at hv
    have eq := A.independent q (show A.entry q (ReciprocalSums.ComplexMultiplication.Analytic.ray q l 1)=
      A.entry q (ReciprocalSums.ComplexMultiplication.Analytic.ray q (e 0) v) from hv)
    have hdir := congrArg direction eq
    have read (i : Option (ZMod q)) (s : (ZMod q)ˣ) :
        direction (ReciprocalSums.ComplexMultiplication.Analytic.ray q i s)=i := by
      cases i <;> simp [direction,ReciprocalSums.ComplexMultiplication.Analytic.ray]
    exact (read _ v).symm.trans (hdir.symm.trans (read l 1))
  · intro i
    obtain ⟨u,h⟩ := hy i
    exact transit (σ^i.val) (e i) u h
  · apply transit (σ^(q+1)) l w
    change G (σ^(q+1)) (A.axis l 1)=(w:ZMod q).val • A.axis l 1 at hw'
    rw [hw',←map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

theorem common_orbit (C : Cover L M (ZMod N)) {f : Form p N}
    (hq : 2<q) (hn : ¬q∣N) (hi : ¬IsSquare (-(p:ZMod q)))
    (hA : OldAt ρ q A.μ) (hD : OldAt ρ q D.μ)
    (hu : ReciprocalSums.ComplexMultiplication.Norm.Stable q f.w L) (hv : ReciprocalSums.ComplexMultiplication.Norm.Stable q f.w M) :
    ∃ (S : Rays ρ q A) (T : Rays ρ q D), ∀ {χ : Quad ℚ} (σ : inertiaOver χ ρ),
      Universal q (q+1) σ → Orbit C S T σ := by
  obtain ⟨S⟩ := rays (A:=A) (f:=f) hq hi hA hu
  obtain ⟨T⟩ := rays (A:=D) (f:=f) hq hi hD hv
  exact ⟨S,T,fun σ hσ => synchronize (f:=f) C S T hq hn hi hA hD hu hσ⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
