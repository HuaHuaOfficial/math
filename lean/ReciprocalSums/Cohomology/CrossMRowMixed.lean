import ReciprocalSums.GaloisActions.CrossGBase
import ReciprocalSums.DescentConditions.CrossDWeaver
import ReciprocalSums.Cohomology.CrossMRowGather
import ReciprocalSums.Cohomology.CrossMRowGood
import ReciprocalSums.LocalConditions.Thin
import ReciprocalSums.LocalConditions.Tame
import ReciprocalSums.LocalOperators.Quays

/-! Finite comparison at the actual Frob-inertia pair, on the same cut
as the two global classes. The missing local split is proved by reciprocity;
a tame calculation then reads out the product of the Weil pairings. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.DescentCohomology.Weave (push_inertia absolute_tame actual_inert inside_cut OtherOdd probe_bound crossing reprLow tick detTwo)
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (repr_val)
open ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.WeilPairing (Symbols)
open ReciprocalSums.WeilPairing.Descent (Split)
open Finset Filter Matrix ReciprocalSums.RayClassGroups ReciprocalSums.Shear
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {α β:ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)} {χ:Quad ℚ} {p n L ℓ e:ℕ} {γ τ δ:GI}

theorem slot_forward (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (e:ℕ) (z:Fin 2→O) (g:GI) :
    ReciprocalSums.CrossPrime.Triad.Shore.slot U e (ReciprocalSums.CrossPrime.Triad.action U g *ᵥ z) = G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) g (ReciprocalSums.CrossPrime.Triad.Shore.slot U e z) := by
  have hr : Rep U (fun c=>ReciprocalSums.CrossPrime.Triad.Shore.slot U c z) (z 0) (z 1) :=
    fun c=>⟨_,_,repr_val c _,repr_val c _,rfl⟩
  have hd : Describes U (ReciprocalSums.CrossPrime.Triad.rho α β g) (ReciprocalSums.CrossPrime.Triad.action U g) := matrix_spec U (ReciprocalSums.CrossPrime.Triad.rho α β) g
  obtain ⟨i,j,hi,hj,he⟩ := rep_map U hd hr e
  refine Eq.trans (ReciprocalSums.CrossPrime.Triad.Shore.use_digits U (ReciprocalSums.CrossPrime.Triad.action U g *ᵥ z) (i:=i) (j:=j) ?_ ?_) he
  · simpa only [mulVec,dotProduct,Fin.sum_univ_two] using hi
  · simpa only [mulVec,dotProduct,Fin.sum_univ_two] using hj

theorem at_precision (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) {g h:GI}
    (hA:digitMat n (ReciprocalSums.CrossPrime.Triad.action U g)=digitMat n (ReciprocalSums.CrossPrime.Triad.action U h)) (he:e≤n)
    {P:ReciprocalSums.CrossPrime.Triad.Geom α β} (hP:(2:ℕ)^e • P=0) : G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) g P=G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) h P := by
  have hk : (2:ℕ)^n • P=0 := by
    obtain ⟨v,hv⟩:=pow_dvd_pow (2:ℕ) he
    rw [hv,mul_comm,mul_smul,hP,nsmul_zero]
  exact close_action hA P hk

theorem fixes_square (haux:ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p n L ℓ γ) (he:e≤n)
    {P:ReciprocalSums.CrossPrime.Triad.Geom α β} (hP:(2:ℕ)^e • P=0) : G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) (γ^2) P=P := by
  have h : digitMat n (ReciprocalSums.CrossPrime.Triad.action U (γ^2)) = digitMat n (ReciprocalSums.CrossPrime.Triad.action U 1) := by
    rw [haux.square,map_one,map_one]
  exact (at_precision U h he hP).trans (by cases P <;> rfl)

variable {I V J:Type} [AddCommGroup I] [CommRing V] [Algebra O V] [Fintype J]
    (M:Dial J V) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    {X Y:GI→V→+ReciprocalSums.CrossPrime.Triad.Geom α β} {a:I→V} {b:GI→I}
    [Fact ℓ.Prime] {Q:Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) ℓ]

theorem cross_row (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ) (haux:ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p n L ℓ γ)
    (hf:∀z:ZI,Ideal.Quotient.mk Q (γ • z)=(Ideal.Quotient.mk Q z)^ℓ)
    (hτ:InQ Q τ) (he:e≤n)
    (ha:Wave e a) (hb:ReciprocalSums.DescentCohomology.Braid.Motion (cutGroup χ) b)
    (hx:Thread (cutGroup χ) a b e X) (hy:Thread (cutGroup χ) a (-b) e Y)
    (ho:AwayInert χ ℓ (2^e) (cup M hα hm hl e a b X Y))
    (hφ:b (γ^2)=0) (hz:∀x,InQ Q x→∀v,X x v=0) :
    line M hα hm hl e (X (γ^2)) (Y τ)=1 := by
  have h₂ : ¬ℓ∣2 := Nat.not_dvd_of_pos_of_lt (by decide) haux.odd
  have hₚ : ¬ℓ∣p := Nat.not_dvd_of_pos_of_lt hp haux.past
  have hi (x:GI) (h:InQ Q x) : x∈cutGroup χ :=
    inside_cut hχ h₂ hₚ (show AtInertia ℓ x from ⟨Q,inferInstance,inferInstance,h⟩)
  have hc := cycle M hα hm hl ha hb hx hy
  have hu := core (X:=X) hα hm hl M ha hb hy ((cutGroup χ).isClosed_of_isOpen (ReciprocalSums.EllipticCurves.Center.cut_open χ))
  have hin : InertPlace χ ℓ := actual_inert hχ haux.inert
  have hs := inert_global (by exact neg_neg_of_pos (by exact_mod_cast hp : (0:ℚ)<p)) hχ hin hc hu ho
  have hz' (x y:GI) (h:InQ Q x) (_:y∈cutGroup χ) : cup M hα hm hl e a b X Y x y=1:=by
    unfold cup line
    apply prod_eq_one
    intro j _
    rw [hz x h,pairing_flip,pairing,Symbols.at_null]
    exact inv_one
  have ht:=crossing h₂ hf hi hτ hs hz'
  have hid : step α β (a (-b (γ^2))) (γ^2) (Y τ)=Y τ:=by
    apply AddMonoidHom.ext
    intro v
    rw [step_at,hφ,neg_zero,ha.origin,one_mul]
    exact fixes_square haux he (hy.apt τ (hi τ hτ) v)
  rwa [cup,hid] at ht

end ReciprocalSums.CrossPrime.Triad.Weave
end


/-! On the same inertial component, the negative row of the inverse twist is
the positive row acted on by one *fixed* linear automorphism, independent of
the varying auxiliary Frobenius. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.DescentCohomology.Weave (push_inertia absolute_tame actual_inert inside_cut OtherOdd probe_bound crossing reprLow tick detTwo)
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (repr_val)
open ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.WeilPairing (Symbols)
open ReciprocalSums.WeilPairing.Descent (Split)
open Filter Matrix
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {α β:ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)} {χ:Quad ℚ} {p n L ℓ e:ℕ} {γ τ δ:GI}

variable {I R:Type} [AddCommGroup I] [CommRing R] [Algebra O R]
    {Y:GI→R→+ReciprocalSums.CrossPrime.Triad.Geom α β} {a:I→R} {b:GI→I}
    [Fact ℓ.Prime] {Q:Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) ℓ]

theorem reverse_value (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ) (haux:ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p n L ℓ γ)
    (hf:∀z:ZI,Ideal.Quotient.mk Q (γ • z)=(Ideal.Quotient.mk Q z)^ℓ)
    (hτ:InQ Q τ) (he:e≤n)
    (ha:Wave e a) (hb:ReciprocalSums.DescentCohomology.Braid.Motion (cutGroup χ) b)
    (hy:Thread (cutGroup χ) a b e Y)
    (hquiet:∀x,InQ Q x→b x=0)
    (hfix:∀x,InQ Q x→∀P:ReciprocalSums.CrossPrime.Triad.Geom α β,(2:ℕ)^e • P=0→G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) x P=P) (v:R) :
    against γ Y τ v = -G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) δ (Y τ v) := by
  have h₂ : ¬ℓ∣2 := Nat.not_dvd_of_pos_of_lt (by decide) haux.odd
  have hₚ : ¬ℓ∣p := Nat.not_dvd_of_pos_of_lt hp haux.past
  have hi (x:GI) (h:InQ Q x) : x∈cutGroup χ :=
    inside_cut hχ h₂ hₚ (show AtInertia ℓ x from ⟨Q,inferInstance,inferInstance,h⟩)
  let f:GI→ReciprocalSums.CrossPrime.Triad.Geom α β := fun g=>if g∈cutGroup χ then Y g v else 0
  have hfe (x:GI) (hx:InQ Q x) : f x=Y x v := ite_eq_left (hi _ hx)
  have hloc : Loc f := by
    intro x
    have hH := ReciprocalSums.EllipticCurves.Center.cut_open χ
    by_cases hx:x∈cutGroup χ
    · filter_upwards [hH.mem_nhds hx,hy.near v x] with y hh ht
      simp only [f,ite_eq_left hx,ite_eq_left (show y∈cutGroup χ from hh),ht]
    filter_upwards [((cutGroup χ).isClosed_of_isOpen hH).isOpen_compl.mem_nhds hx] with y hh
    simp only [f,ite_eq_right hx,ite_eq_right (show y∉cutGroup χ from hh)]
  have hk (x:GI) : (2:ℕ)^e • f x=0 := by
    unfold f
    split_ifs with h
    · exact hy.apt _ h _
    exact nsmul_zero _
  have hadd (x y:GI) (hx:InQ Q x) (hh:InQ Q y) : f (x*y)=f x+f y := by
    rw [hfe _ (hx.mul hh),hfe _ hx,hfe _ hh,hy.at_zero ha hb (hi _ hx) (hi _ hh)
      (hquiet _ hx), hfix _ hx _ (hy.apt _ (hi _ hh) _)]
  have hv:=push_inertia hf hτ
  have h:=absolute_tame h₂ hf hv hloc hadd hk
  rw [show γ⁻¹*(γ*τ*γ⁻¹)*γ=τ by group,hfe _ hv,hfe _ hτ] at h
  have hP:=hy.apt _ (hi _ hτ) v
  have hkill:(ℓ+1) • Y τ v=0 := by
    obtain ⟨l,hv⟩:=(pow_dvd_pow (2:ℕ) (Nat.le.step he)).trans haux.minus
    rw [hv,mul_comm,mul_smul,hP,nsmul_zero]
  rw [add_smul,one_smul] at hkill
  have hshift:G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) γ⁻¹ (Y τ v)=G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) γ (Y τ v):=by
    conv_lhs => rw [←fixes_square haux he hP]
    rw [←G5.CTSk.act_mul,pow_two,inv_mul_cancel_left]
  rw [against_at,h,eq_neg_of_add_eq_zero_left hkill,G5.CTSk.act_neg,hshift,
    at_precision U haux.close he hP]

def flipTate (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (δ:GI) : (Fin 2→O) →ₗ[O] (Fin 2→O) :=
  -(ReciprocalSums.CrossPrime.Triad.action U δ).mulVecLin

theorem flipTate_at (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (δ:GI) (z:Fin 2→O) :
    flipTate U δ z= -(ReciprocalSums.CrossPrime.Triad.action U δ *ᵥ z) := rfl

theorem flipTate_injective (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (δ:GI) :
    Function.Injective (flipTate U δ) := by
  have hinv (z:Fin 2→O) : flipTate U δ⁻¹ (flipTate U δ z)=z:=by
    rw [flipTate_at,flipTate_at,Matrix.mulVec_neg,neg_neg,Matrix.mulVec_mulVec,
      ←map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec]
  exact Function.LeftInverse.injective hinv

theorem slot_flip (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (δ:GI) (e:ℕ) (z:Fin 2→O) :
    ReciprocalSums.CrossPrime.Triad.Shore.slot U e (flipTate U δ z) = -G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) δ (ReciprocalSums.CrossPrime.Triad.Shore.slot U e z) := by
  rw [flipTate_at,map_neg,slot_forward]


open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Radial ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary
theorem roll_inertia {r:ℕ} {S:Finset ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {t:cutGroup χ}
    {ψ:cutGroup χ→*Digit (height r)}
    (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ) (haux:ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p n L ℓ γ)
    (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    (hr:¬ℓ∣r) (u:Oˣ) (N:ℕ) {g:GI} (hg:InQ Q g) :
    ReciprocalSums.DescentCohomology.Braid.roll θ r ψ u N g=0 := by
  have h₂ : ¬ℓ∣2 := Nat.not_dvd_of_pos_of_lt (by decide) haux.odd
  have hₚ : ¬ℓ∣p := Nat.not_dvd_of_pos_of_lt hp haux.past
  have ha:=inside_cut hχ h₂ hₚ (show AtInertia ℓ g from ⟨Q,inferInstance,inferInstance,hg⟩)
  have ht : θ ⟨g,ha⟩=1 :=
    hθ.2.2.2.1 _ ⟨ha,ℓ,(Fact.out:ℓ.Prime),h₂,Q,inferInstance,inferInstance,hg⟩
  have hv : ψ ⟨g,ha⟩=1 := by
    apply hψ.2.2.1 _
    refine ⟨Q,inferInstance,?_,hg⟩
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff _ ℓ]
    exact hr
  rw [ReciprocalSums.DescentCohomology.Braid.roll_value u N _ ha]
  change (PadicInt.toZModPow (N+1) (u.val*(θ ⟨_,ha⟩).toAdd),(ψ ⟨_,ha⟩).toAdd)=_
  rw [ht,hv]
  simp

/-- A single threshold fixed by the curve.  The roll and fixedness
statements hold at every auxiliary prime in the history, including the
new prime. No choice of a common inertia lift is made. -/
theorem auxiliary_quiet (hα:α≠0) (hm:β≠0) (hl:α≠β) :
    ∃ L₀:ℕ,∀{p r:ℕ} [Fact r.Prime] {δ:GI} {χ:Quad ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)}
      {S:Finset ℕ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {t:cutGroup χ}
      {ψ:cutGroup χ→*Digit (height r)},
      0<p → Cuts (-(p:ℚ)) χ → Visible (cutGroup χ) S θ → Signed r t ψ →
      ∀(u:Oˣ) (N:ℕ) {q T B:ℕ} {g:GI}, ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p T B q g →
      L₀<q → q≠r →
      (∀x:GI,AtInertia q x→ReciprocalSums.DescentCohomology.Braid.roll θ r ψ u N x=0) ∧
      (∀x:GI,AtInertia q x→∀e:ℕ,∀z:ReciprocalSums.CrossPrime.Triad.Geom α β,(2:ℕ)^e • z=0→G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) x z=z) := by
  obtain ⟨L₀,hL₀⟩:=fix_tors_large hα hm hl
  refine ⟨L₀,?_⟩
  intro p r hr δ χ U S θ t ψ hp hχ hθ hψ u N q T B g hx hq hne
  let : Fact q.Prime:=⟨hx.prime⟩
  have hnq:¬q∣r:=fun hd=>hne ((Nat.prime_dvd_prime_iff_eq hx.prime hr.out).mp hd)
  refine ⟨?_,hL₀ q hq⟩
  rintro x ⟨Q,hQ,hP,hi⟩
  exact roll_inertia hp hχ hx hθ hψ hnq u N hi


end ReciprocalSums.CrossPrime.Triad.Weave
end

/-! The arithmetic switch at a single true inert prime. Both cochains have
the forward phase. The same γ and the same actual inertia element yield
the shifted product at fixed integral axes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.DescentCohomology.Weave (push_inertia absolute_tame actual_inert inside_cut OtherOdd probe_bound crossing reprLow tick detTwo)
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (repr_val)
open ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.WeilPairing (Symbols)
open ReciprocalSums.WeilPairing.Descent (Split)
open Filter Finset
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {α β:ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)} {χ:Quad ℚ} {p n L ℓ e:ℕ} {γ τ δ:GI}
    {I R J:Type} [Fintype J] [AddCommGroup I] [CommRing R] [Algebra O R]
    {X Y:GI→R→+ReciprocalSums.CrossPrime.Triad.Geom α β} {a:I→R} {b:GI→I}
    [Fact ℓ.Prime] {Q:Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) ℓ]
    (M:Dial J R) (hα:α≠0) (hm:β≠0) (hl:α≠β)

theorem finite_switch (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ) (haux:ReciprocalSums.CrossPrime.Triad.Auxiliary U χ δ p n L ℓ γ)
    (hf:∀z:ZI,Ideal.Quotient.mk Q (γ • z)=(Ideal.Quotient.mk Q z)^ℓ)
    (hτ:InQ Q τ) (he:e≤n)
    (ha:Wave e a) (hb:ReciprocalSums.DescentCohomology.Braid.Motion (cutGroup χ) b) (hanti:ReciprocalSums.DescentCohomology.Braid.Reflects χ b)
    (hx:Thread (cutGroup χ) a b e X) (hy:Thread (cutGroup χ) a b e Y)
    (hφ:b (γ^2)=0) (hz:∀x,InQ Q x→∀v,X x v=0)
    (hquiet:∀x,InQ Q x→b x=0)
    (hfix:∀x,InQ Q x→∀P:ReciprocalSums.CrossPrime.Triad.Geom α β,(2:ℕ)^e • P=0→G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) x P=P)
    (v:R) {x y:GI} {C D:ℕ}
    (ht:∀g,twistedRes dyad y g∈cutGroup χ) (hne:χ x≠χ y)
    (hc:Split ⊤ (2^e) (localValue dyad x
      (cup M hα hm hl e a b (C • X) (shiftBy v (against γ Y)))))
    (hd:Split ⊤ (2^e) (localValue dyad y
      (cup M hα hm hl e a b (D • X) (shiftBy v (against γ Y)))))
    (ho:OtherOdd χ ℓ (2^e) (cup M hα hm hl e a b X (shiftBy v (against γ Y)))) :
    (∏j,pairing hα hm hl e ((C*D) • X (γ^2) (M.b j))
      (-G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) δ (Y τ (v*M.c j))))=1 := by
  have hγ:γ∉cutGroup χ:=by
    change χ γ≠1
    rw [haux.sign]
    decide
  have hy':=(hy.negative_at hanti hγ).translated v
  have ho':=away_two_paid M hα hm hl ha hb hx hy' ht hne hc hd ho
  have hh:=cross_row M hα hm hl hp hχ haux hf hτ he ha hb (hx.multiplied (C*D)) hy' ho' hφ
    (fun g hg w=>by rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,hz _ hg,nsmul_zero])
  unfold line at hh
  refine Eq.trans (prod_congr rfl (fun j _=>?_)) hh
  rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,shiftBy_at,
    reverse_value hp hχ haux hf hτ he ha hb hy hquiet hfix]

theorem move_limit (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (δ:GI) {C D:ℕ} (hC:0<C) (hD:0<D)
    (x y:J→Fin 2→O)
    (h:∀b:ℕ,(∏j,pairing hα hm hl b (C • ReciprocalSums.CrossPrime.Triad.Shore.slot U b (x j))
      (-G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) δ (D • ReciprocalSums.CrossPrime.Triad.Shore.slot U b (y j))))=1) :
    (∑j,(x j 0*flipTate U δ (y j) 1 - x j 1*flipTate U δ (y j) 0))=0 := by
  have hmixed := exact_wedge hα hm hl U (fun j=>C • x j) (fun j=>D • flipTate U δ (y j)) (by
    intro b
    refine Eq.trans (prod_congr rfl (fun j _=>?_)) (h b)
    rw [map_nsmul,map_nsmul,slot_flip]
    have hv : G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) δ (D • ReciprocalSums.CrossPrime.Triad.Shore.slot U b (y j)) = D • G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) δ (ReciprocalSums.CrossPrime.Triad.Shore.slot U b (y j)) :=
      map_nsmul (G5.CTSk.actHom (ReciprocalSums.CrossPrime.Triad.stable α β) δ) D _
    rw [hv]
    have hn (z:ReciprocalSums.CrossPrime.Triad.Geom α β) : D • (-z) = -(D • z):= by
      exact (map_neg (nsmulAddMonoidHom D) z)
    rw [hn])
  have hc : (C:O)*(D:O)≠0:=by exact_mod_cast (Nat.mul_pos hC hD).ne'
  apply mul_left_cancel₀ hc
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans (sum_congr rfl fun j _=>?_) hmixed
  simp only [Pi.smul_apply,nsmul_eq_mul]
  ring

end ReciprocalSums.CrossPrime.Triad.Weave
end


/-! Recover the actual old image bound from the paid cochain data.
The transverse observation may be rotated through any fixed injective
change of its Tate axes. Its rank is measured before this change. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.DescentCohomology.Weave (push_inertia absolute_tame actual_inert inside_cut OtherOdd probe_bound crossing reprLow tick detTwo)
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed (repr_val)
open ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial Wave)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.WeilPairing (Symbols)
open ReciprocalSums.WeilPairing.Descent (Split)
open Module ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves.Evaluation Filter Finset
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {α β:ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)} {χ:Quad ℚ}
    {I R J:Type} [Fintype J] [CommRing R] [Algebra O R] {δ:GI}

def rotateRows (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (δ:GI) (R:Type) :
    (R→ReciprocalSums.EllipticCurves.Evaluation.V O) →ₗ[O] (R→ReciprocalSums.EllipticCurves.Evaluation.V O) where
  toFun f j:=flipTate U δ (f j)
  map_add' f g:=funext fun j=>map_add (flipTate U δ) (f j) (g j)
  map_smul' c f:=funext fun j=>map_smul (flipTate U δ) c (f j)

theorem rotate_rank (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (δ:GI) (W:R→ₗ[O](R→ReciprocalSums.EllipticCurves.Evaluation.V O)) :
    finrank O (LinearMap.range ((rotateRows U δ R).comp W)) =
      finrank O (LinearMap.range W) := by
  have h : Function.Injective (rotateRows U δ R) := by
    intro f g h
    funext j
    exact flipTate_injective U δ (congrFun h j)
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective _ h _).finrank_eq.symm

variable {n k r s : ℕ} {p : ArithmeticFiber n} (L : Lens p)
    (M : Dial J (L.space s)) (hα:α≠0) (hm:β≠0) (hl:α≠β)

theorem mixed_bound (U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)) (δ:GI)
    (hr:r ≤ s) (hs:s≤k) (hD:0<L.test.natDegree)
    (Y:Submodule O (World χ I (L.space k) → ReciprocalSums.EllipticCurves.Evaluation.V O)) (g:I→cutGroup χ)
    (he:∀f∈Y,∀ x a b,f (x,a+b) = f (x,a) + f (x,b))
    (hk:∀f∈Y,∀ x a,f (x,tick L k ^ r * a) = 0)
    (w:L.space k → ReciprocalSums.EllipticCurves.Evaluation.V O) (hw:∀a b, w (a+b)=w a+w b)
    (hz:∀a,w (tick L k ^ s * a)=0)
    (W:L.space k →ₗ[O] (L.space k → ReciprocalSums.EllipticCurves.Evaluation.V O)) (hW:∀a b,W a b=w (a*b))
    (hread:r*(2^n*L.test.natDegree)≤finrank O (LinearMap.range W))
    (hcup:∀ f∈Y,∀ v:L.space s, ∃C D:ℕ, 0<C ∧ 0<D ∧ ∀b:ℕ,
      (∏j,pairing hα hm hl b (C • ReciprocalSums.CrossPrime.Triad.Shore.slot U b (f (g,reprLow L hs (M.b j))))
        (-G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable α β) δ (D • ReciprocalSums.CrossPrime.Triad.Shore.slot U b (w (reprLow L hs (v*M.c j))))))=1) :
    finrank O (Y.map (ReciprocalSums.DescentCohomology.Shore.readAt g)) ≤ s*(2^n*L.test.natDegree) := by
  refine probe_bound L M hr hs hD Y g he hk (fun x=>flipTate U δ (w x)) ?_ ?_
    ((rotateRows U δ _).comp W) ?_ ?_ ?_
  · intro a b
    rw [hw,map_add]
  · intro a
    rw [hz,map_zero]
  · intro a b
    exact congrArg (flipTate U δ) (hW a b)
  · rwa [rotate_rank]
  · intro f hf v
    obtain ⟨C,D,hC,hD',ha⟩:=hcup f hf v
    exact move_limit hα hm hl U δ hC hD' (fun j=>f (g,reprLow L hs (M.b j)))
      (fun j=>w (reprLow L hs (v*M.c j))) ha

end ReciprocalSums.CrossPrime.Triad.Weave
end
