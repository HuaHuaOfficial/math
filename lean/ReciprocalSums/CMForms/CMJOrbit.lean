import ReciprocalSums.CMForms.CMActiveOrbit
import ReciprocalSums.KummerTheory.Orbit
import ReciprocalSums.Descent.ComplexMultiplication.CMChart

/-! Two actual j-invariants of a cyclic level structure,
including the q+1 neighbours lifted on the same line. No independent
permutation of the two j-coordinates is allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Frame
open Velu InertDisk ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM
open ReciprocalSums.EllipticCurves.CM.RealSlope
open scoped Classical
variable {ι : AA →+* ℂ} {N p q : ℕ} {T : Tables ι N}
variable {k : Type} [Field k] {ρ : ZI →+* k} {χ : Quad ℚ}
variable {σ : inertiaOver χ ρ} {L : PeriodPair} {a b d e : ℂ}

def jr {F : Type*} [Field F] (u : F) : F :=
  (16*u^2*(1-u)^2)⁻¹ * (16*(1-u+u^2))^3

/-- Source first, target second, retaining the convention of the actual N-cover. -/
def js (T : Tables ι N) : Fin 2 → AA := ![jr T.top.μ, jr T.bot.μ]

theorem js_bottom (T : Tables ι N) : js T 1=jm T := by
  dsimp only [jm]
  rw [WeierstrassCurve.j_eq,ReciprocalSums.EllipticCurves.discriminant,c4]
  rfl

theorem jr_cusp (A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b) :
    ι (jr A.μ)⁻¹ = cusp L.lattice.toAddSubgroup := by
  rw [presented (WD.marked A) (WD.nonzero_period L)]
  simp only [jr,map_inv₀,map_mul,map_pow,map_ofNat,map_add,map_sub,map_one,A.eq]
  simp [div_eq_mul_inv,mul_comm]

theorem jr_same (A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b)
    (B : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L d e) : jr A.μ = jr B.μ :=
  inv_injective (ι.injective ((jr_cusp A).trans (jr_cusp B).symm))

theorem jr_map {F L : Type*} [Field F] [Field L] (g : F →+* L) (u : F) :
    g (jr u) = jr (g u) := by simp [jr,map_ofNat]

variable [Fact q.Prime] (hq : 2<q) (hn : ¬q∣N)
variable (T)
theorem js_raised (l : Option (ZMod q)) :
    js (raised T hq hn l)=![jr (T.top.child l T.top.μ),
      jr (T.bot.child (direction (qray T.cover l)) T.bot.μ)] := by
  obtain ⟨A,hA,_⟩ := T.top.actual_child l hq
  obtain ⟨D,hD,_⟩ := T.bot.actual_child (direction (qray T.cover l)) hq
  rw [←hA,←hD]
  funext i
  fin_cases i
  · exact jr_same (raised T hq hn l).top A
  · exact jr_same (raised T hq hn l).bot D

variable {T} [CharP k q]

theorem js_move {S : Rays ρ q T.top} {D : Rays ρ q T.bot} {g : GI}
    {l m : Option (ZMod q)} (hm : Both T.cover S D g l m) :
    g ∘ js (raised T hq hn l)=js (raised T hq hn m) := by
  have he := hm.1.choose
  have hf := hm.2.choose
  rw [S.value,S.value] at he
  rw [D.value,D.value] at hf
  rw [js_raised,js_raised]
  funext i
  fin_cases i
  · exact (jr_map g.toRingHom _).trans (congrArg jr he)
  · exact (jr_map g.toRingHom _).trans (congrArg jr hf)

def JOrbit (T : Tables ι N) (hq : 2<q) (hn : ¬q∣N) (σ : inertiaOver χ ρ) : Prop :=
  ∀ l : Option (ZMod q), ∃ e : Fin (q+1) ≃ Option (ZMod q), e 0=l ∧
    (∀ i : Fin (q+1), (σ^i.val).val.val ∘ js (raised T hq hn l)=js (raised T hq hn (e i))) ∧
    (σ^(q+1)).val.val ∘ js (raised T hq hn l)=js (raised T hq hn l)

theorem js_cycle {S : Rays ρ q T.top} {D : Rays ρ q T.bot}
    (ho : Orbit T.cover S D σ) : JOrbit T hq hn σ := by
  intro l
  obtain ⟨e,he,hi,hc⟩ := ho.2 l
  exact ⟨e,he,fun i => js_move hq hn (hi i),js_move hq hn hc⟩

include hq in
theorem jr_special {x : AA} {u : k} (h : Sp ρ x u) (hu : u≠0) (hv : 1-u≠0) :
    Sp ρ (jr x) (jr u) := by
  have hr : Sp ρ 16 16 := by simpa only [map_ofNat] using Sp.integral ρ (16:ZI)
  have hc : (2:k)≠0 := by
    have h₂ : ((2:ℕ):k)≠0 := fun he => hq.not_ge (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff k q 2).mp he))
    simpa only [Nat.cast_ofNat] using h₂
  have hc' : (16:k)≠0 := by rw [show (16:k)=(2:k)^4 by norm_num];exact pow_ne_zero 4 hc
  have hm := spSub (Sp.one ρ) h
  exact (((hr.mul (power h 2)).mul (power hm 2)).inv
    (mul_ne_zero (mul_ne_zero hc' (pow_ne_zero 2 hu)) (pow_ne_zero 2 hv))).mul
      (power (hr.mul (hm.add (power h 2))) 3)

include hq in
theorem jr_children {A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b} (hw : Wave q σ A) :
    ∃ u : k, Sp ρ (jr A.μ) u ∧ ∀ l : Option (ZMod q), Sp ρ (jr (A.child l A.μ)) (u^q) := by
  obtain ⟨v,hv,h⟩ := hw.1.1.1
  have hv' := hw.1.1.2.equiv (spSub (Sp.one ρ) h)
  refine ⟨jr v,jr_special hq h hv hv',fun l => ?_⟩
  let g := _root_.frobenius k q
  have hv₂ : 1-g v≠0 := by
    rw [←map_one g,←map_sub];exact (map_ne_zero_iff g g.injective).mpr hv'
  change Sp ρ _ (g (jr v))
  rw [jr_map]
  exact jr_special hq (hw.2.1 l _ _ h) ((map_ne_zero_iff g g.injective).mpr hv) hv₂

def JFrob (T : Tables ι N) (hq : 2<q) (hn : ¬q∣N) (ρ : ZI →+* k) : Prop :=
  ∃ r : Fin 2 → k, (∀ i, Sp ρ (js T i) (r i)) ∧
    ∀ l : Option (ZMod q), ∀ i, Sp ρ (js (raised T hq hn l) i) (r i ^ q)

theorem js_frob (ha : Wave q σ T.top) (hb : Wave q σ T.bot) : JFrob T hq hn ρ := by
  obtain ⟨u,hu,hu'⟩ := jr_children hq ha
  obtain ⟨v,hv,hv'⟩ := jr_children hq hb
  refine ⟨![u,v],?_,?_⟩
  · intro i;fin_cases i
    · exact hu
    · exact hv
  · intro l i
    rw [js_raised]
    fin_cases i
    · exact hu' l
    · exact hv' _

/-- No Galois or Frobenius assertion on the two j-values is assumed here. -/
theorem j_pair [IsAlgClosed k] [NeZero N] {f : Form p N}
    (hi : ¬IsSquare (-(p:ZMod q))) (hσ : Universal q (q+1) σ)
    (hT : OldAt ρ q T.top.μ) (hY : OldAt ρ q T.bot.μ)
    (hu : ReciprocalSums.ComplexMultiplication.Norm.Stable q f.w T.src) (hv : ReciprocalSums.ComplexMultiplication.Norm.Stable q f.w T.tgt) :
    JOrbit T hq hn σ ∧ JFrob T hq hn ρ := by
  obtain ⟨S,D,ho⟩ := common_orbit (f:=f) (A:=T.top) (D:=T.bot)
    T.cover hq hn hi hT hY hu hv
  exact ⟨js_cycle hq hn (ho σ hσ),js_frob hq hn
    (InertDisk.along hq hi hσ T.top hT hu).1 (InertDisk.along hq hi hσ T.bot hY hv).1⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
end
