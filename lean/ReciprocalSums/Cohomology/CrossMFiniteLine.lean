import ReciprocalSums.Cohomology.CrossMSteady
import ReciprocalSums.Cohomology.CrossMGerm
import ReciprocalSums.PrincipalSeries.Fall

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.DescentCohomology.Braid (vanish_difference)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {I J R W:Type} [Fintype J] [CommRing R] [Algebra O R]
  [CommRing W] {u:Ultrafilter I} {m₀ m₁:ℚ} {U:Axes (Geom m₀ m₁)}
  {a:I→ℕ} {lam0:(I→cutGroup χ)→R} {L:I→cutGroup χ→R}
  {g:I→cutGroup χ→R→+Geom m₀ m₁} {b e:ℕ}

structure FiniteLine (b:ℕ) (T:cutGroup χ→W) (z:cutGroup χ→W→+Geom m₀ m₁) : Prop where
  near : ∀t,Loc (fun x=>z x t)
  cap : ∀x t,(2:ℕ)^b • z x t=0
  law : ∀x y t,z (x*y) t = z x t + move m₀ m₁ x (z y (T x*t))

def fixedRow (b e:ℕ) (δ:O) (w:R→+Geom m₀ m₁)
    (T:cutGroup χ→R) (z:cutGroup χ→R→+Geom m₀ m₁) (x:cutGroup χ) : R→+Geom m₀ m₁ :=
  (2:ℕ)^(e-b) • ((z x).comp (AddMonoidHom.mulLeft (algebraMap O R δ))) -
  ((move m₀ m₁ x).comp (w.comp (AddMonoidHom.mulLeft (T x))) - w)

theorem fixedRow_value (b e:ℕ) (δ:O) (w:R→+Geom m₀ m₁)
    (T:cutGroup χ→R) (z:cutGroup χ→R→+Geom m₀ m₁) (x:cutGroup χ) (t:R) :
    fixedRow b e δ w T z x t =
      (2:ℕ)^(e-b) • z x (δ • t) - (move m₀ m₁ x (w (T x*t)) - w t) := by
  rw [Algebra.smul_def]
  rfl

theorem FiniteLine.correct {T:cutGroup χ→R} {z:cutGroup χ→R→+Geom m₀ m₁}
    (hz:FiniteLine e T z) (hT:Loc T)
    (ht:∀x y,(2:R)^b ∣ T (x*y)-T x*T y)
    (hb:b≤e) (δ:O) (w:R→+Geom m₀ m₁) (hc:∀t,(2:ℕ)^b • w t=0) :
    FiniteLine b T (fixedRow b e δ w T z) := by
  constructor
  · intro t x
    have ha:∀ᶠ y:cutGroup χ in 𝓝 x,move m₀ m₁ y (w (T x*t))=move m₀ m₁ x (w (T x*t)) :=
      (loc_move (w (T x*t))).pre continuous_subtype_val x
    filter_upwards [hz.near (δ • t) x,hT x,ha] with y hy hj hs
    rw [fixedRow_value,fixedRow_value,hj,hs,hy]
  · intro x t
    rw [fixedRow_value,smul_sub,←mul_smul,←pow_add,Nat.add_sub_of_le hb,hz.cap,
      smul_sub,←map_nsmul,hc,hc,map_zero,sub_zero,sub_zero]
  · intro x y t
    have ha:w (T (x*y)*t)=w (T y*(T x*t)) := by
      apply vanish_difference w hc
      rw [←mul_assoc,mul_comm (T y),←sub_mul]
      exact dvd_mul_of_dvd_left (ht _ _) _
    simp only [fixedRow_value,hz.law,smul_add,ha,move_mul,map_sub,map_nsmul,
      mul_smul_comm]
    abel
theorem FiniteLine.descend {T:cutGroup χ→R} {z:cutGroup χ→R→+Geom m₀ m₁}
    (hz:FiniteLine b T z) (P:R→+*W) (hs:Function.Surjective P)
    (hk:∀x t,P t=0 → z x t=0) :
    ∃v:cutGroup χ→W→+Geom m₀ m₁, FiniteLine b (P ∘ T) v ∧ ∀x t,v x (P t)=z x t := by
  have hsur:=hs
  choose f hf using hsur
  have he (x:cutGroup χ) (t:R) : z x (f (P t))=z x t := by
    rw [←sub_eq_zero,←map_sub]
    exact hk _ _ (by rw [map_sub,hf,sub_self])
  let v:cutGroup χ→W→+Geom m₀ m₁ := fun x => AddMonoidHom.mk' (fun t => z x (f t)) (by
    intro y t
    obtain ⟨y,rfl⟩:=hs y
    obtain ⟨t,rfl⟩:=hs t
    rw [←map_add,he,he,he,map_add])
  have hv (x:cutGroup χ) (t:R) : v x (P t)=z x t := he x t
  refine ⟨v,⟨fun t=>hz.near (f t),fun x t=>hz.cap x (f t),?_⟩,hv⟩
  intro x y t
  obtain ⟨t,rfl⟩:=hs t
  rw [Function.comp_apply,←map_mul,hv,hv,hv,hz.law]

theorem Tracks.descent (tr:Tracks u a L g) (ha:Tendsto a (u:Filter I) atTop)
    (hl:∀x:I→cutGroup χ,Near u (fun i=>L i (x i)) (lam0 x))
    (hL:∀ᶠ i in (u:Filter I),Loc (L i) ∧
      ∀x y,(2:R)^a i ∣ L i (x*y)-L i x*L i y)
    (B:Module.Basis J O R) (P:R→+*W) (hs:Function.Surjective P)
    (c:R) (hk:∀t,P t=0 ↔ c∣t)
    (h:I→cutGroup χ) (hh:lam0 h = -1)
    (h₀:∀x:I→cutGroup χ,∀t:R,
      orientAt U u h (register U u a g) (x,c*t)=0) :
    let δ:O:=(TateImage.limit u (overCut U χ) h + 1).det
    let w:R→+ReciprocalSums.EllipticCurves.Evaluation.V O:=rebate U u h _ (tr.inside ha hl) 1
    ∀b:ℕ,∀ᶠ i in (u:Filter I),∃v:cutGroup χ→W→+Geom m₀ m₁,
      FiniteLine b (P ∘ L i) v ∧ ∀x t,
      v x (P t)=(2:ℕ)^(a i-b) • g i x (δ • t) -
        (move m₀ m₁ x (slot U b (w (L i x*t))) - slot U b (w t)) := by
  intro δ w b
  have he:=tr.refund ha hl B id c h hh h₀ b
  filter_upwards [tr.capped,tr.law,tr.near,hL,ha.eventually (eventually_ge_atTop b),he]
    with i hcap hlaw hnear hLl hi hid
  have hbase:FiniteLine (a i) (L i) (g i):=⟨hnear,hcap,hlaw⟩
  let r: R→+Geom m₀ m₁:=(slot U b).comp w
  have hr:=hbase.correct hLl.1
    (fun x y=>(pow_dvd_pow (2:R) hi).trans (hLl.2 x y))
    hi δ r (fun _=>slot_tors U b _)
  have ht (x:cutGroup χ) (t:R) (ht:P t=0) :
      fixedRow b (a i) δ r (L i) (g i) x t=0 := by
    obtain ⟨v,rfl⟩:=(hk t).mp ht
    rw [fixedRow_value,sub_eq_zero,←smul_mul_assoc]
    have h₁:=hid x v
    change (2:ℕ)^(a i-b) • g i x ((δ • c)*v) =
      move m₀ m₁ x (slot U b (-offset U u h _ (c*(L i x*v)))) -
      slot U b (-offset U u h _ (c*v)) at h₁
    change _ = move m₀ m₁ x (slot U b (-offset U u h _ (1*(L i x*(c*v))))) -
      slot U b (-offset U u h _ (1*(c*v)))
    rw [one_mul,one_mul,mul_left_comm (L i x)]
    exact h₁
  obtain ⟨v,hv,hv'⟩:=hr.descend P hs ht
  refine ⟨v,hv,fun x t=>?_⟩
  rw [hv',fixedRow_value]
  rfl


end ReciprocalSums.CrossPrime.Triad.Shore
end

noncomputable section
set_option autoImplicit false
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (representative repr_val)
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.CrossPrime.Triad.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.DescentCohomology.Braid (vanish_difference)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "DX" => ℕ×ℕ

theorem tracks_of_dossier {χ:Quad ℚ} {m₀ m₁:ℚ} {R:Type} [CommRing R] [Algebra O R]
    (u:Ultrafilter ℕ) (r:ℕ→ℕ) (μ:ℕ→cutGroup χ→R)
    {P:ℕ→ℕ→(cutGroup χ→R→+Geom m₀ m₁)→Prop}
    (hp:∀e:ℕ,∀ᶠ i in (u:Filter ℕ),∃g:cutGroup χ→R→+Geom m₀ m₁,
      (∀t, Loc (fun x => g x t)) ∧ (∀x t,(2:ℕ)^e • g x t=0) ∧
      (∀x y t,g (x*y) t=g x t+G5.CTSk.act (stable m₀ m₁) x.val (g y (μ i x*t))) ∧ P e i g) :
    ∃g:DX→cutGroup χ→R→+Geom m₀ m₁, Tracks (twin r u) (fun j=>j.1+1) (μ ∘ Prod.snd) g ∧
      ∀ᶠ j in (twin r u:Filter DX),P (j.1+1) j.2 (g j) := by
  let Q := fun j:DX => fun g:cutGroup χ→R→+Geom m₀ m₁ =>
    (∀t,Loc (fun x=>g x t)) ∧ (∀x t,(2:ℕ)^(j.1+1) • g x t=0) ∧
    (∀x y t,g (x*y) t=g x t+G5.CTSk.act (stable m₀ m₁) x.val (g y (μ j.2 x*t))) ∧ P (j.1+1) j.2 g
  have hw:∀ᶠ j in (twin r u:Filter DX),∃g,Q j g :=
    (twin_iff r u _).mpr (Eventually.of_forall fun i=>hp (r i + 1))
  have hx (j:DX) : ∃g,(∃w,Q j w) → Q j g := by
    by_cases hj:∃g,Q j g
    · exact ⟨_,fun _ => hj.choose_spec⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose g hg using hx
  have hP:=hw.mono hg
  exact ⟨g,⟨hP.mono fun _ h=>h.1,hP.mono fun _ h=>h.2.1,
    hP.mono fun _ h=>h.2.2.1⟩,hP.mono fun _ h=>h.2.2.2⟩


end ReciprocalSums.CrossPrime.Triad.Shore
