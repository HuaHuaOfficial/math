import ReciprocalSums.CMForms.CMAlpha

/-! Equivariance under relabelling (not invariance of a q-kernel),
and actual abscissa slope at every geometric nonzero q-torsion point.
The chart in the last theorem is the one constructed by the previous comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.CM.RealSlope ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.Diophantine.Division ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical

variable {m : AA} {g : GI} {J : Type*} [AddCommGroup J] [Fintype J]

theorem galois_x (hg : g m = m) (P : Points m) :
    g (xc P) = xc (onPoints g.toRingHom (m:=m) (n:=m) hg P) := by
  cases P with
  | zero => exact map_one g
  | some x y _ => rfl

theorem galois_push {v v' : J → AA} (hg : g m = m)
    (π : Equiv.Perm J) (hπ : π 0 = 0) (hv : ∀ i : J, i ≠ 0 → g (v i) = v' (π i))
    (t : AA) : g (push m t v) = push m (g t) v' := by
  have he := map_push g.toRingHom (v:=v) (v':=fun i => g (v i)) (fun _ _ => rfl) m t
  change g (push m t v) = push (g m) (g t) (fun i => g (v i)) at he
  rw [he,hg]
  unfold push
  rw [permute π hπ (v:=fun i => g (v i)) (v':=v') hv,permute π hπ (v:=fun i => g (v i)) (v':=v') hv]

theorem galois_line {q : ℕ} [NeZero q] (hg : g m = m)
    (j j' : ZMod q →+ Points m) (u : (ZMod q)ˣ)
    (he : onPoints g.toRingHom (m:=m) (n:=m) hg (j 1) = j' (u : ZMod q)) (t : AA) :
    g (push m t (fun i => xc (j i))) = push m (g t) (fun i => xc (j' i)) := by
  let π : Equiv.Perm (ZMod q) := {
    toFun := fun i => (u:ZMod q) * i
    invFun := fun i => (↑u⁻¹:ZMod q) * i
    left_inv := u.inv_mul_cancel_left
    right_inv := u.mul_inv_cancel_left }
  refine galois_push hg π (mul_zero _) ?_ t
  intro i _
  change g (xc (j i)) = xc (j' (π i))
  rw [galois_x hg]
  apply congrArg (fun P : Points m => xc P)
  let G := pointHom g.toRingHom (m:=m) (n:=m) hg
  have hG : G (j 1) = j' (u:ZMod q) := he
  have h₀ : i.val • (1:ZMod q) = i := by rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  have h₁ : π i = i.val • (u:ZMod q) := by
    change (u:ZMod q) * i = _
    rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
  calc
    G (j i) = G (j (i.val • (1:ZMod q))) := by rw [h₀]
    _ = j' (π i) := by rw [map_nsmul,map_nsmul,hG,h₁,map_nsmul]

theorem galois_nsmul {q : ℕ} [NeZero q] (hg : g m = m)
    (j j' : ZMod q →+ Points m) (u : (ZMod q)ˣ)
    (he : onPoints g.toRingHom (m:=m) (n:=m) hg (j 1) = (u:ZMod q).val • j' 1) (t : AA) :
    g (push m t (fun i => xc (j i))) = push m (g t) (fun i => xc (j' i)) := by
  refine galois_line hg j j' u ?_ t
  rw [he,←map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

end ReciprocalSums.ComplexMultiplication.Norm

namespace ReciprocalSums.EllipticCurves.CM.RealSlope
open ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.Diophantine.Division ReciprocalSums.Diophantine.Division.Kummer Good WeierstrassCurve
open scoped Classical
variable {k : Type} [Field k] {ρ : ZI →+* k}
  {q : ℕ} [Fact q.Prime] [CharP k q] {β : AA} {R : Affine AA}
  {M : Type*} [AddCommGroup M] [Fintype M] {u w : ℤ} [IsAlgClosed k]

private theorem at_chart (W : WeierstrassCurve (store ρ))
    [(W.map (drop ρ)).IsElliptic] (hW : W.map (inc ρ) = R) [R.IsElliptic]
    (hq : 2 < q) (hM : Fintype.card M = q^2) (j : M →+ R.Point) (hj : Function.Injective j)
    (hz : ∀ a, q • j a = 0) (T : M →+ M)
    (ht : ∀ a, T (T a) = u • a + w • T a)
    (hn : ReciprocalSums.ComplexMultiplication.IrreducibleAt u w q)
    (hk : ∀ a, j a ≠ 0 → j (T a) ≠ 0 → xc (j a) ≠ 0 → Sp ρ (xc (j a))⁻¹ 0 →
      UnitAt ρ (xc (j a) / xc (j (T a))))
    {P : R.Point} (hp : P ≠ 0) (hP : q • P = 0) :
    (xc P ≠ 0 ∧ Sp ρ (xc P)⁻¹ 0) ∧ UnitAt ρ ((xc P)⁻¹ ^ ((q^2-1)/2) / (q:AA)) := by
  subst R
  have v := place (q:=q) ρ
  have h : Uniform (inc ρ) W q := by
    refine uniform_chart v hq hM j hj hz T ht hn ?_
    intro a ha
    by_cases h₁ : j (T a) = 0
    · exact ⟨Or.inl h₁,Or.inl h₁⟩
    have h₀ : j a ≠ 0 := by
      intro h'
      have ha' : a = 0 := hj (h'.trans (map_zero j).symm)
      exact h₁ (by rw [ha',map_zero T,map_zero j])
    obtain ⟨hx,hs⟩ := small (q:=q) h₀ ha
    exact deep_unit (q:=q) h₀ ha (hk a h₀ h₁ hx hs)
  refine ⟨small (q:=q) hp (h.1 P hP),?_⟩
  exact reg (inverse_slope v hq h (xc P) ((root_iff hq hp).mpr hP))

theorem abscissa_chart (hq : 2 < q) (hb : Clean ρ β)
    {p b n : ℕ} (hi : ¬IsSquare (-(p:ZMod q))) (hd : ¬q ∣ n) :
    ∀ (_hM : Fintype.card M = q^2) (j : M →+ Points β), Function.Injective j →
      (∀ a, q • j a = 0) → ∀ T : M →+ M,
      (∀ a, T (T a) = (-(degree p b n : ℤ)) • a + (2*(1-(n:ℤ)*b)) • T a) →
      (∀ a, j a ≠ 0 → j (T a) ≠ 0 → xc (j a) ≠ 0 → Sp ρ (xc (j a))⁻¹ 0 →
         UnitAt ρ (xc (j a) / xc (j (T a)))) →
      ∀ P : Points β, P ≠ 0 → q • P = 0 →
        (xc P ≠ 0 ∧ Sp ρ (xc P)⁻¹ 0) ∧ UnitAt ρ ((xc P)⁻¹ ^ ((q^2-1)/2) / (q:AA)) := by
  let _ := good_zero hb
  intro hM j hj hz T ht hk P hp hP
  obtain ⟨W,hw,hs⟩ := good_model hq hb
  let _ := hs
  refine at_chart W hw hq hM j hj hz T ht ?_ hk hp hP
  intro z
  simpa using alpha_no_root hi b hd z

end ReciprocalSums.EllipticCurves.CM.RealSlope

namespace ReciprocalSums.ComplexMultiplication.Analytic.Frame
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.Good ReciprocalSums.Selmer ReciprocalSums.Frobenius
open ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.Diophantine.Division PeriodPair
open scoped Classical
variable {L : PeriodPair} {a b : ℂ} {ι : AA →+* ℂ} {q : ℕ}
  {k : Type} [Field k] {ρ : ZI →+* k} [Fact q.Prime] [CharP k q] [IsAlgClosed k]
  (A : Frame ι L a b)

theorem q_value (hq : 2<q) (hb : Clean ρ A.μ)
    {p u c n d : ℕ} {ω : ℂ} (he : d^2+p=4*u*c)
    (hw : ω^2+(d:ℂ)*ω+(u:ℂ)*c=0)
    (hwL : ∀ z∈L.lattice, (n:ℂ)*ω*z∈L.lattice)
    (hi : ¬IsSquare (-(p:ZMod q))) (hn : ¬q∣n) :
    ∀ P : Points A.μ, P≠0 → q • P=0 →
      (xc P ≠ 0 ∧ Sp ρ (xc P)⁻¹ 0) ∧ UnitAt ρ ((xc P)⁻¹ ^ ((q^2-1)/2) / (q:AA)) := by
  let v := 1+2*(n:ℂ)*ω
  have hv (z) (hz : z∈L.lattice) : v*z∈L.lattice := by
    have he : v*z=z+(n:ℂ)*ω*(z+z) := by unfold v;ring
    rw [he]
    exact L.lattice.add_mem hz (hwL _ (L.lattice.add_mem hz hz))
  have hm (z : ℂ) (hz : z+z∈L.lattice) : v*z-z∈L.lattice := by
    rw [show v*z-z=(n:ℂ)*ω*(z+z) by unfold v;ring]
    exact hwL _ hz
  have he' : v^2 = -(degree p d n:ℂ)+(↑(2*(1-(n:ℤ)*d):ℤ):ℂ)*v := by
    simpa [v] using alpha_relation he hw n
  have hq₂ : Fintype.card (Plane q)=q^2 := by
    rw [Fintype.card_prod,ZMod.card,pow_two]
  refine RealSlope.abscissa_chart (b:=d) hq hb hi hn hq₂ (A.entry q) (A.independent q)
    A.torsion (action hv q) ?_ (A.proportion hq hb (degree_odd he n)
      (degree_avoids hi d n) _ he' hv (hm _ A.D.ta) (hm _ A.D.tb))
  exact quadratic hv _ _ (by push_cast; simpa using he')

theorem q_inverse (hq : 2<q) (hb : Clean ρ A.μ)
    {p u c n d : ℕ} {ω : ℂ} (he : d^2+p=4*u*c)
    (hw : ω^2+(d:ℂ)*ω+(u:ℂ)*c=0)
    (hwL : ∀ z∈L.lattice, (n:ℂ)*ω*z∈L.lattice)
    (hi : ¬IsSquare (-(p:ZMod q))) (hn : ¬q∣n) :
    ∀ P : Points A.μ, P≠0 → q • P=0 →
      xc P ≠ 0 ∧ Sp ρ (xc P)⁻¹ 0 :=
  fun P hp ht => (A.q_value hq hb he hw hwL hi hn P hp ht).1

end ReciprocalSums.ComplexMultiplication.Analytic.Frame
