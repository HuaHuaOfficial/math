import ReciprocalSums.LocalConditions.Switch
import ReciprocalSums.LocalConditions.Tame
import ReciprocalSums.LocalConditions.Against
import ReciprocalSums.KummerTheory.Fixed
import ReciprocalSums.LocalConditions.Gather
import ReciprocalSums.LocalConditions.Thin

/-! Finite comparison at the actual Frob-inertia pair, on the same cut
as the two global classes. The missing local split is proved by reciprocity;
a tame calculation then reads out the product of the Weil pairings. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent
open Finset Filter Matrix ReciprocalSums.RayClassGroups ReciprocalSums.Shear
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {m:ℚ} {U:Axes (Geom m)} {χ:Quad ℚ} {p n L ℓ e:ℕ} {γ τ δ:GI}

theorem slot_forward (U:Axes (Geom m)) (e:ℕ) (z:Fin 2→O) (g:GI) :
    slot U e (action U g *ᵥ z) = act m g (slot U e z) := by
  have hr : Rep U (fun c=>slot U c z) (z 0) (z 1) :=
    fun c=>⟨_,_,repr_val c _,repr_val c _,rfl⟩
  have hd : Describes U (rho m g) (action U g) := matrix_spec U (rho m) g
  obtain ⟨i,j,hi,hj,he⟩ := rep_map U hd hr e
  refine Eq.trans (use_digits U (action U g *ᵥ z) (i:=i) (j:=j) ?_ ?_) he
  · simpa only [mulVec,dotProduct,Fin.sum_univ_two] using hi
  · simpa only [mulVec,dotProduct,Fin.sum_univ_two] using hj

theorem at_precision (U:Axes (Geom m)) {g h:GI}
    (hA:digitMat n (action U g)=digitMat n (action U h)) (he:e≤n)
    {P:Geom m} (hP:(2:ℕ)^e • P=0) : act m g P=act m h P := by
  have hk : (2:ℕ)^n • P=0 := by
    obtain ⟨v,hv⟩:=pow_dvd_pow (2:ℕ) he
    rw [hv,mul_comm,mul_smul,hP,smul_zero]
  let z:Fin 2→O := fun j=>(ReciprocalSums.EllipticCurves.Inert.integral U n P j:O)
  have hz:slot U n z=P := by
    unfold z
    rw [slot_step U (le_refl n) hk,Nat.sub_self,pow_zero,one_smul]
  have hD (i j:Fin 2) : ReciprocalSums.TateModule.digits n (action U g i j) =
      ReciprocalSums.TateModule.digits n (action U h i j) := congrFun (congrFun hA i) j
  have hs (i:Fin 2) : ReciprocalSums.TateModule.digits n ((action U g *ᵥ z) i) =
      ReciprocalSums.TateModule.digits n ((action U h *ᵥ z) i):=by
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,hD]
  rw [←hz,←slot_forward,←slot_forward]
  exact use_digits U (action U g *ᵥ z) ((hs 0).trans (repr_val n _)) ((hs 1).trans (repr_val n _))

theorem fixes_square (haux:Auxiliary U χ δ p n L ℓ γ) (he:e≤n)
    {P:Geom m} (hP:(2:ℕ)^e • P=0) : act m (γ^2) P=P := by
  have h : digitMat n (action U (γ^2)) = digitMat n (action U 1) := by
    rw [haux.square,map_one,map_one]
  exact (at_precision U h he hP).trans (act_one P)

variable {I V J:Type} [AddCommGroup I] [CommRing V] [Algebra O V] [Fintype J]
    (M:Dial J V) (hm:m≠0) (hl:m≠1)
    {X Y:GI→V→+Geom m} {a:I→V} {b:GI→I}
    [Fact ℓ.Prime] {Q:Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) ℓ]

theorem cross_row (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ) (haux:Auxiliary U χ δ p n L ℓ γ)
    (hf:∀z:ZI,Ideal.Quotient.mk Q (γ • z)=(Ideal.Quotient.mk Q z)^ℓ)
    (hτ:InQ Q τ) (he:e≤n)
    (ha:Wave e a) (hb:Braid.Motion (cutGroup χ) b)
    (hx:Thread (cutGroup χ) a b e X) (hy:Thread (cutGroup χ) a (-b) e Y)
    (ho:AwayInert χ ℓ (2^e) (cup M hm hl e a b X Y))
    (hφ:b (γ^2)=0) (hz:∀x,InQ Q x→∀v,X x v=0) :
    line M hm hl e (X (γ^2)) (Y τ)=1 := by
  have h₂ : ¬ℓ∣2 := Nat.not_dvd_of_pos_of_lt (by decide) haux.odd
  have hₚ : ¬ℓ∣p := Nat.not_dvd_of_pos_of_lt hp haux.past
  have hi (x:GI) (h:InQ Q x) : x∈cutGroup χ :=
    inside_cut hχ h₂ hₚ (show AtInertia ℓ x from ⟨Q,inferInstance,inferInstance,h⟩)
  have hc := cycle M hm hl ha hb hx hy
  have hu := core (X:=X) hm hl M ha hb hy ((cutGroup χ).isClosed_of_isOpen (Center.cut_open χ))
  have hin : InertPlace χ ℓ := actual_inert hχ haux.inert
  have hs := inert_global (by exact neg_neg_of_pos (by exact_mod_cast hp : (0:ℚ)<p)) hχ hin hc hu ho
  have hz' (x y:GI) (h:InQ Q x) (_:y∈cutGroup χ) : cup M hm hl e a b X Y x y=1:=by
    unfold cup line
    apply prod_eq_one
    intro j _
    rw [hz x h,pairing_flip,pairing,Symbols.at_null]
    exact inv_one
  have ht:=crossing h₂ hf hi hτ hs hz'
  have hid : step m (a (-b (γ^2))) (γ^2) (Y τ)=Y τ:=by
    apply AddMonoidHom.ext
    intro v
    rw [step_at,hφ,neg_zero,ha.origin,one_mul]
    exact fixes_square haux he (hy.apt τ (hi τ hτ) v)
  rwa [cup,hid] at ht

end ReciprocalSums.DescentCohomology.Weave
end


/-! On the same inertial component, the negative row of the inverse twist is
the positive row acted on by one *fixed* linear automorphism, independent of
the varying auxiliary Frobenius. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent
open Filter Matrix
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {m:ℚ} {U:Axes (Geom m)} {χ:Quad ℚ} {p n L ℓ e:ℕ} {γ τ δ:GI}

theorem fix_tors_large (hm:m≠0) (hl:m≠1) :
    ∃L₀:ℕ, ∀ q:ℕ, ∀[Fact q.Prime], L₀<q → ∀g:GI, AtInertia q g →
      ∀e:ℕ, ∀P:Geom m, (2:ℕ)^e • P=0 → act m g P=P := by
  have h₀ : ι ℚ m ≠ 0 := fun h => hm ((ι ℚ).injective (h.trans (map_zero _).symm))
  have h₁ : ι ℚ m ≠ 1 := fun h => hl ((ι ℚ).injective (h.trans (map_one _).symm))
  obtain ⟨L₀,hL,hgood⟩:=ReciprocalSums.EllipticCurves.CM.RealSlope.initial_uniform {ι ℚ m}
  refine ⟨L₀,?_⟩
  intro q hq h g hg e P hP
  obtain ⟨Q,hQ,hchar,hi⟩:=hg
  let k:=FractionRing (ZI ⧸ Q)
  let : CharP k q := IsFractionRing.charP (ZI ⧸ Q) q
  let ρ:ZI→+*k := (algebraMap (ZI ⧸ Q) k).comp (Ideal.Quotient.mk Q)
  have hi' : Inertia ρ g := fun x=>congrArg (algebraMap (ZI ⧸ Q) k) (hi x)
  have H:=(hgood q h k ρ (ι ℚ m) (Finset.mem_singleton_self _) h₀ h₁).2 g hi'
  obtain ⟨hβ,hf⟩:=H
  have h2 : ¬q∣2 := Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_lt hL h)
  exact hf _ (fun hh=>h2 (hq.out.dvd_of_dvd_pow hh)) P hP

variable {I R:Type} [AddCommGroup I] [CommRing R] [Algebra O R]
    {Y:GI→R→+Geom m} {a:I→R} {b:GI→I}
    [Fact ℓ.Prime] {Q:Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) ℓ]

theorem reverse_value (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ) (haux:Auxiliary U χ δ p n L ℓ γ)
    (hf:∀z:ZI,Ideal.Quotient.mk Q (γ • z)=(Ideal.Quotient.mk Q z)^ℓ)
    (hτ:InQ Q τ) (he:e≤n)
    (ha:Wave e a) (hb:Braid.Motion (cutGroup χ) b)
    (hy:Thread (cutGroup χ) a b e Y)
    (hquiet:∀x,InQ Q x→b x=0)
    (hfix:∀x,InQ Q x→∀P:Geom m,(2:ℕ)^e • P=0→act m x P=P) (v:R) :
    against γ Y τ v = -act m δ (Y τ v) := by
  have h₂ : ¬ℓ∣2 := Nat.not_dvd_of_pos_of_lt (by decide) haux.odd
  have hₚ : ¬ℓ∣p := Nat.not_dvd_of_pos_of_lt hp haux.past
  have hi (x:GI) (h:InQ Q x) : x∈cutGroup χ :=
    inside_cut hχ h₂ hₚ (show AtInertia ℓ x from ⟨Q,inferInstance,inferInstance,h⟩)
  let f:GI→Geom m := fun g=>if g∈cutGroup χ then Y g v else 0
  have hfe (x:GI) (hx:InQ Q x) : f x=Y x v := ite_eq_left (hi _ hx)
  have hloc : Loc f := by
    intro x
    have hH := Center.cut_open χ
    by_cases hx:x∈cutGroup χ
    · filter_upwards [hH.mem_nhds hx,hy.near v x] with y hh ht
      simp only [f,ite_eq_left hx,ite_eq_left (show y∈cutGroup χ from hh),ht]
    filter_upwards [((cutGroup χ).isClosed_of_isOpen hH).isOpen_compl.mem_nhds hx] with y hh
    simp only [f,ite_eq_right hx,ite_eq_right (show y∉cutGroup χ from hh)]
  have hk (x:GI) : (2:ℕ)^e • f x=0 := by
    unfold f
    split_ifs with h
    · exact hy.apt _ h _
    exact smul_zero _
  have hadd (x y:GI) (hx:InQ Q x) (hh:InQ Q y) : f (x*y)=f x+f y := by
    rw [hfe _ (hx.mul hh),hfe _ hx,hfe _ hh,hy.at_zero ha hb (hi _ hx) (hi _ hh)
      (hquiet _ hx), hfix _ hx _ (hy.apt _ (hi _ hh) _)]
  have hv:=push_inertia hf hτ
  have h:=absolute_tame h₂ hf hv hloc hadd hk
  rw [show γ⁻¹*(γ*τ*γ⁻¹)*γ=τ by group,hfe _ hv,hfe _ hτ] at h
  have hP:=hy.apt _ (hi _ hτ) v
  have hkill:(ℓ+1) • Y τ v=0 := by
    obtain ⟨l,hv⟩:=(pow_dvd_pow (2:ℕ) (Nat.le.step he)).trans haux.minus
    rw [hv,mul_comm,mul_smul,hP,smul_zero]
  rw [add_smul,one_smul] at hkill
  have hshift:act m γ⁻¹ (Y τ v)=act m γ (Y τ v):=by
    conv_lhs => rw [←fixes_square haux he hP]
    rw [←act_mul,pow_two,inv_mul_cancel_left]
  rw [against_at,h,eq_neg_of_add_eq_zero_left hkill,act_neg,hshift,
    at_precision U haux.close he hP]

def flipTate (U:Axes (Geom m)) (δ:GI) : (Fin 2→O) →ₗ[O] (Fin 2→O) :=
  -(action U δ).mulVecLin

theorem flipTate_at (U:Axes (Geom m)) (δ:GI) (z:Fin 2→O) :
    flipTate U δ z= -(action U δ *ᵥ z) := rfl

theorem flipTate_injective (U:Axes (Geom m)) (δ:GI) :
    Function.Injective (flipTate U δ) := by
  have hinv (z:Fin 2→O) : flipTate U δ⁻¹ (flipTate U δ z)=z:=by
    rw [flipTate_at,flipTate_at,Matrix.mulVec_neg,neg_neg,Matrix.mulVec_mulVec,
      ←map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec]
  exact Function.LeftInverse.injective hinv

theorem slot_flip (U:Axes (Geom m)) (δ:GI) (e:ℕ) (z:Fin 2→O) :
    slot U e (flipTate U δ z) = -act m δ (slot U e z) := by
  rw [flipTate_at,map_neg,slot_forward]


open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Radial ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary
theorem roll_inertia {r:ℕ} {S:Finset ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {t:cutGroup χ}
    {ψ:cutGroup χ→*Digit (height r)}
    (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ) (haux:Auxiliary U χ δ p n L ℓ γ)
    (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    (hr:¬ℓ∣r) (u:Oˣ) (N:ℕ) {g:GI} (hg:InQ Q g) :
    Braid.roll θ r ψ u N g=0 := by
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
  rw [Braid.roll_value u N _ ha]
  change (PadicInt.toZModPow (N+1) (u.val*(θ ⟨_,ha⟩).toAdd),(ψ ⟨_,ha⟩).toAdd)=_
  rw [ht,hv]
  simp

/-- A single threshold fixed by the curve.  The roll and fixedness
statements hold at every auxiliary prime in the history, including the
new prime. No choice of a common inertia lift is made. -/
theorem auxiliary_quiet (hm:m≠0) (hl:m≠1) :
    ∃ L₀:ℕ,∀{p r:ℕ} [Fact r.Prime] {δ:GI} {χ:Quad ℚ} {U:Axes (Geom m)}
      {S:Finset ℕ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {t:cutGroup χ}
      {ψ:cutGroup χ→*Digit (height r)},
      0<p → Cuts (-(p:ℚ)) χ → Visible (cutGroup χ) S θ → Signed r t ψ →
      ∀(u:Oˣ) (N:ℕ) {q T B:ℕ} {g:GI}, Auxiliary U χ δ p T B q g →
      L₀<q → q≠r →
      (∀x:GI,AtInertia q x→Braid.roll θ r ψ u N x=0) ∧
      (∀x:GI,AtInertia q x→∀e:ℕ,∀z:Geom m,(2:ℕ)^e • z=0→act m x z=z) := by
  obtain ⟨L₀,hL₀⟩:=fix_tors_large hm hl
  refine ⟨L₀,?_⟩
  intro p r hr δ χ U S θ t ψ hp hχ hθ hψ u N q T B g hx hq hne
  let : Fact q.Prime:=⟨hx.prime⟩
  have hnq:¬q∣r:=fun hd=>hne ((Nat.prime_dvd_prime_iff_eq hx.prime hr.out).mp hd)
  refine ⟨?_,hL₀ q hq⟩
  rintro x ⟨Q,hQ,hP,hi⟩
  exact roll_inertia hp hχ hx hθ hψ hnq u N hi


end ReciprocalSums.DescentCohomology.Weave
end

/-! The arithmetic switch at a single true inert prime. Both cochains have
the forward phase. The same γ and the same actual inertia element yield
the shifted product at fixed integral axes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent
open Filter Finset
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {m:ℚ} {U:Axes (Geom m)} {χ:Quad ℚ} {p n L ℓ e:ℕ} {γ τ δ:GI}
    {I R J:Type} [Fintype J] [AddCommGroup I] [CommRing R] [Algebra O R]
    {X Y:GI→R→+Geom m} {a:I→R} {b:GI→I}
    [Fact ℓ.Prime] {Q:Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) ℓ]
    (M:Dial J R) (hm:m≠0) (hl:m≠1)

theorem finite_switch (hp:0<p) (hχ:Cuts (-(p:ℚ)) χ) (haux:Auxiliary U χ δ p n L ℓ γ)
    (hf:∀z:ZI,Ideal.Quotient.mk Q (γ • z)=(Ideal.Quotient.mk Q z)^ℓ)
    (hτ:InQ Q τ) (he:e≤n)
    (ha:Wave e a) (hb:Braid.Motion (cutGroup χ) b) (hanti:Braid.Reflects χ b)
    (hx:Thread (cutGroup χ) a b e X) (hy:Thread (cutGroup χ) a b e Y)
    (hφ:b (γ^2)=0) (hz:∀x,InQ Q x→∀v,X x v=0)
    (hquiet:∀x,InQ Q x→b x=0)
    (hfix:∀x,InQ Q x→∀P:Geom m,(2:ℕ)^e • P=0→act m x P=P)
    (v:R) {x y:GI} {C D:ℕ}
    (ht:∀g,twistedRes dyad y g∈cutGroup χ) (hne:χ x≠χ y)
    (hc:Split ⊤ (2^e) (localValue dyad x
      (cup M hm hl e a b (C • X) (shiftBy v (against γ Y)))))
    (hd:Split ⊤ (2^e) (localValue dyad y
      (cup M hm hl e a b (D • X) (shiftBy v (against γ Y)))))
    (ho:OtherOdd χ ℓ (2^e) (cup M hm hl e a b X (shiftBy v (against γ Y)))) :
    (∏j,pairing hm hl e ((C*D) • X (γ^2) (M.b j))
      (-act m δ (Y τ (v*M.c j))))=1 := by
  have hγ:γ∉cutGroup χ:=by
    change χ γ≠1
    rw [haux.sign]
    decide
  have hy':=(hy.negative_at hanti hγ).translated v
  have ho':=away_two_paid M hm hl ha hb hx hy' ht hne hc hd ho
  have hh:=cross_row M hm hl hp hχ haux hf hτ he ha hb (hx.multiplied (C*D)) hy' ho' hφ
    (fun g hg w=>by rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,hz _ hg,smul_zero])
  unfold line at hh
  refine Eq.trans (prod_congr rfl (fun j _=>?_)) hh
  rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,shiftBy_at,
    reverse_value hp hχ haux hf hτ he ha hb hy hquiet hfix]

theorem move_limit (U:Axes (Geom m)) (δ:GI) {C D:ℕ} (hC:0<C) (hD:0<D)
    (x y:J→Fin 2→O)
    (h:∀b:ℕ,(∏j,pairing hm hl b (C • slot U b (x j))
      (-act m δ (D • slot U b (y j))))=1) :
    (∑j,(x j 0*flipTate U δ (y j) 1 - x j 1*flipTate U δ (y j) 0))=0 := by
  have hmixed := exact_wedge hm hl U (fun j=>C • x j) (fun j=>D • flipTate U δ (y j)) (by
    intro b
    refine Eq.trans (prod_congr rfl (fun j _=>?_)) (h b)
    rw [map_nsmul,map_nsmul,slot_flip]
    have hv : act m δ (D • slot U b (y j)) = D • act m δ (slot U b (y j)) :=
      map_nsmul (actHom m δ) D _
    rw [hv]
    have hn (z:Geom m) : D • (-z) = -(D • z):= by
      exact (map_neg (nsmulAddMonoidHom D) z)
    rw [hn])
  have hc : (C:O)*(D:O)≠0:=by exact_mod_cast (Nat.mul_pos hC hD).ne'
  apply mul_left_cancel₀ hc
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans (sum_congr rfl fun j _=>?_) hmixed
  simp only [Pi.smul_apply,nsmul_eq_mul]
  ring

end ReciprocalSums.DescentCohomology.Weave
end


/-! Recover the actual old image bound from the paid cochain data.
The transverse observation may be rotated through any fixed injective
change of its Tate axes. Its rank is measured before this change. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Good
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent
open Module ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves.Evaluation Filter Finset
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {m:ℚ} {U:Axes (Geom m)} {χ:Quad ℚ}
    {I R J:Type} [Fintype J] [CommRing R] [Algebra O R] {δ:GI}

def rotateRows (U:Axes (Geom m)) (δ:GI) (R:Type) :
    (R→V O) →ₗ[O] (R→V O) where
  toFun f j:=flipTate U δ (f j)
  map_add' f g:=funext fun j=>map_add (flipTate U δ) (f j) (g j)
  map_smul' c f:=funext fun j=>map_smul (flipTate U δ) c (f j)

theorem rotate_rank (U:Axes (Geom m)) (δ:GI) (W:R→ₗ[O](R→V O)) :
    finrank O (LinearMap.range ((rotateRows U δ R).comp W)) =
      finrank O (LinearMap.range W) := by
  have h : Function.Injective (rotateRows U δ R) := by
    intro f g h
    funext j
    exact flipTate_injective U δ (congrFun h j)
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective _ h _).finrank_eq.symm

variable {n k r s : ℕ} {p : ArithmeticFiber n} (L : Lens p)
    (M : Dial J (L.space s)) (hm:m≠0) (hl:m≠1)

theorem mixed_bound (U:Axes (Geom m)) (δ:GI)
    (hr:r ≤ s) (hs:s≤k) (hD:0<L.test.natDegree)
    (Y:Submodule O (World χ I (L.space k) → V O)) (g:I→cutGroup χ)
    (he:∀f∈Y,∀ x a b,f (x,a+b) = f (x,a) + f (x,b))
    (hk:∀f∈Y,∀ x a,f (x,tick L k ^ r * a) = 0)
    (w:L.space k → V O) (hw:∀a b, w (a+b)=w a+w b)
    (hz:∀a,w (tick L k ^ s * a)=0)
    (W:L.space k →ₗ[O] (L.space k → V O)) (hW:∀a b,W a b=w (a*b))
    (hread:r*(2^n*L.test.natDegree)≤finrank O (LinearMap.range W))
    (hcup:∀ f∈Y,∀ v:L.space s, ∃C D:ℕ, 0<C ∧ 0<D ∧ ∀b:ℕ,
      (∏j,pairing hm hl b (C • slot U b (f (g,reprLow L hs (M.b j))))
        (-act m δ (D • slot U b (w (reprLow L hs (v*M.c j))))))=1) :
    finrank O (Y.map (readAt g)) ≤ s*(2^n*L.test.natDegree) := by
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
    exact move_limit hm hl U δ hC hD' (fun j=>f (g,reprLow L hs (M.b j)))
      (fun j=>w (reprLow L hs (v*M.c j))) ha

end ReciprocalSums.DescentCohomology.Weave
end
