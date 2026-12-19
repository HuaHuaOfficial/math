import ReciprocalSums.PrincipalSeries.Fall
import ReciprocalSums.PrincipalSeries.Discount

/-! Transport the same normalized finite line to the other dyadic place.
The output is a genuine row, contracted at every Galois element, with
the original odd invoice and the high Kummer board simultaneously. -/
noncomputable section
set_option maxHeartbeats 450000
set_option autoImplicit false
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.DescentCohomology ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Shore
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m:ℚ} {I J R W:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {e C:ℕ} {b:Γ ℚ→I} {s:G₂→I} {a:I→R} {a':I→W}
    {a₀ b₀ b₂:Γ ℚ} {D:I→Geom m}
    {T:R→+*W} {M:Dial J R}

def spread (v:cutGroup χ→W→+Geom m) (x:GI) : W→+Geom m :=
  if h:x∈cutGroup χ then v ⟨x,h⟩ else 0

lemma spread_val (v:cutGroup χ→W→+Geom m) (x:GI) (hx:x∈cutGroup χ) :
    spread v x=v ⟨x,hx⟩:=dif_pos hx

theorem expand_line {v:cutGroup χ→W→+Geom m}
    (hv:FiniteLine e (fun x:cutGroup χ=>a' (b x.val)) v) :
    Weave.Thread (cutGroup χ) a' b e (spread v) := by
  refine ⟨fun x hx t=>?_,fun t x=>?_,fun x hx y hy=>?_⟩
  · rw [spread_val v x hx]
    exact hv.cap _ _
  · by_cases hx:x∈cutGroup χ
    · have hh:∀ᶠ z:GI in 𝓝[(cutGroup χ:Set GI)] x,spread v z t=spread v x t := by
        apply (eventually_nhds_subtype_iff (cutGroup χ:Set GI) ⟨x,hx⟩
          (fun z=>spread v z t=spread v x t)).mp
        filter_upwards [hv.near t ⟨x,hx⟩] with z hz
        rw [spread_val _ _ z.property,spread_val _ _ hx]
        exact hz
      rwa [nhdsWithin_eq_nhds.mpr ((cut_open χ).mem_nhds hx)] at hh
    · have ho:=((cutGroup χ).isClosed_of_isOpen (cut_open χ)).isOpen_compl
      filter_upwards [ho.mem_nhds hx] with z hz
      simp only [spread,dif_neg hx,dif_neg (show z∉cutGroup χ from hz)]
  · rw [spread_val v _ ((cutGroup χ).mul_mem hx hy),spread_val v x hx,spread_val v y hy]
    exact AddMonoidHom.ext fun t=>hv.law ⟨x,hx⟩ ⟨y,hy⟩ t

theorem reverse_shift (hanti:Reflects χ b) (hs:χ a₀≠χ b₂)
    (x:GI) (hx:x∈cutGroup χ) (j:I) :
    let τ:=b₂⁻¹*a₀
    act m τ⁻¹ (shiftedPair m (-b) (orient m b₂ b₀ D) (τ*x*τ⁻¹) j)=
      shiftedPair m b (orient m a₀ b₀ D) x j := by
  intro τ
  have ht:τ∉cutGroup χ:=by
    intro he
    change χ (b₂⁻¹*a₀)=1 at he
    rw [map_mul,map_inv,inv_mul_eq_one] at he
    exact hs he.symm
  rw [shiftedPair,Pi.neg_apply,hanti τ ht x hx,neg_neg,shiftedPair]
  change actHom m τ⁻¹ (_-_) = _
  rw [map_sub]
  change act m τ⁻¹ (act m _ (act m _ _)) - act m τ⁻¹ (act m _ _) =
    act m x (act m _ _) - act m _ _
  rw [←act_mul,←act_mul,←act_mul,←act_mul,
    show τ⁻¹*(τ*x*τ⁻¹)*(b₂⁻¹*b₀)=x*(a₀⁻¹*b₀) by dsimp [τ]; group,
    show τ⁻¹*(b₂⁻¹*b₀)=a₀⁻¹*b₀ by dsimp [τ]; group]

def rotateLine (τ:GI) (C:ℕ) (v:cutGroup χ→W→+Geom m) (g:cutGroup χ) : W→+Geom m :=
  (2:ℕ)^C • ((actHom m τ⁻¹).comp (v (TateImage.reflect χ τ g)))

lemma rotateLine_apply (τ:GI) (C:ℕ) (v:cutGroup χ→W→+Geom m)
    (g:cutGroup χ) (t:W) :
    rotateLine τ C v g t=(2:ℕ)^C • act m τ⁻¹ (v (TateImage.reflect χ τ g) t):=rfl

theorem rotated {τ:GI} (ht:τ∉cutGroup χ) (hanti:Reflects χ b)
    {v:cutGroup χ→W→+Geom m}
    (hv:FiniteLine e (fun x:cutGroup χ=>a' (b x.val)) v) :
    FiniteLine e (fun x:cutGroup χ=>a' ((-b) x.val)) (rotateLine τ C v) := by
  constructor
  · intro t
    have hc:Continuous (TateImage.reflect χ τ) := by
      apply Continuous.subtype_mk
      change Continuous (fun g:cutGroup χ=>(TateImage.reflect χ τ g).val)
      simp only [TateImage.reflect_val]
      exact (continuous_const.mul continuous_subtype_val).mul continuous_const
    intro g
    filter_upwards [(hv.near t).pre hc g] with x hx
    rw [rotateLine_apply,rotateLine_apply]
    exact congrArg (fun z=>(2:ℕ)^C • act m τ⁻¹ z) hx
  · intro x t
    rw [rotateLine_apply,smul_comm]
    change (2:ℕ)^C • ((2:ℕ)^e • actHom m τ⁻¹ _) = _
    rw [←map_nsmul,hv.cap,map_zero,smul_zero]
  · intro g f t
    rw [rotateLine_apply,rotateLine_apply,rotateLine_apply,map_mul,hv.law]
    simp only [TateImage.reflect_val,Pi.neg_apply,hanti τ ht _ g.property]
    change (2:ℕ)^C • actHom m τ⁻¹ (_ + act m (τ*g.val*τ⁻¹) _) =
      _ + move m g ((2:ℕ)^C • act m τ⁻¹ _)
    rw [map_add,smul_add,map_nsmul]
    congr 2
    change act m τ⁻¹ (act m (τ*g.val*τ⁻¹) _) = act m g.val (act m τ⁻¹ _)
    rw [←act_mul,←act_mul,show τ⁻¹*(τ*g.val*τ⁻¹)=g.val*τ⁻¹ by group]

/-- The exact preimage row comes from one and the same collection of
division points, not from a new source term. -/
theorem make_lift (hanti:Reflects χ b) (hs:χ a₀≠χ b₂)
    (hP:∀i,T (a i)=a' i) (M:Dial J R) (C:ℕ)
    (δ:R) (w:R→+Geom m) (hw:∀t,(2:ℕ)^e • w t=0)
    {v:cutGroup χ→W→+Geom m}
    (hv:FiniteLine e (fun x:cutGroup χ=>a' (b x.val)) v)
    (hf:∀g:cutGroup χ,∀t:R,v g (T t)=
      (∑j,(PadicInt.toZModPow e (M.coeff (t*(δ*a j)))).val •
        shiftedPair m (-b) (orient m b₂ b₀ D) g.val j) -
      (act m g.val (w (a (b g.val)*t))-w t)) :
    ∃Y:GI→W→+Geom m, Weave.Thread (cutGroup χ) a' (-b) e Y ∧
      ChargedLift χ M a T b e C D a₀ b₀ δ Y := by
  let τ:=b₂⁻¹*a₀
  have ht:τ∉cutGroup χ:=by
    intro he
    change χ (b₂⁻¹*a₀)=1 at he
    rw [map_mul,map_inv,inv_mul_eq_one] at he
    exact hs he.symm
  let w':R→+Geom m:=(2:ℕ)^C • ((actHom m τ⁻¹).comp w)
  refine ⟨spread (rotateLine τ C v),expand_line (rotated ht hanti hv),w',?_,?_⟩
  · intro t
    change (2:ℕ)^e • ((2:ℕ)^C • actHom m τ⁻¹ (w t))=0
    rw [smul_comm,←map_nsmul,hw,map_zero,smul_zero]
  intro g hg t
  rw [spread_val _ g hg,rotateLine_apply,hf,TateImage.reflect_val,hanti τ ht g hg]
  change (2:ℕ)^C • actHom m τ⁻¹ ((∑j,_) -
    (act m (τ*g*τ⁻¹) (w (a (-b g)*t))-w t)) = _
  rw [map_sub,map_sum,map_sub,smul_sub,Finset.smul_sum,smul_sub]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [map_nsmul,smul_comm]
    exact congrArg (fun z=>(PadicInt.toZModPow e (M.coeff (t*(δ*a j)))).val •
      ((2:ℕ)^C • z)) (reverse_shift (D:=D) (b₀:=b₀) hanti hs g hg j)
  · change (2:ℕ)^C • act m τ⁻¹ (act m (τ*g*τ⁻¹) _) - _ =
      actHom m g ((2:ℕ)^C • act m τ⁻¹ _) - _
    rw [map_nsmul]
    change _ = (2:ℕ)^C • act m g (act m τ⁻¹ _) - _
    rw [←act_mul,←act_mul,show τ⁻¹*(τ*g*τ⁻¹)=g*τ⁻¹ by group]
    rfl


theorem opposite_at {t:G₂→I}
    (h:∀g,b (twistedRes dyad a₀⁻¹ g)+t g=0) (D:I→Geom m) (g:G₂) (j:I) :
    twistedPoint dyad a₀⁻¹ m
      (shiftedPair m b (orient m a₀ b₀ D) (twistedRes dyad a₀⁻¹ g) j) =
      shifted (m:k₂) t (fun l=>branchAt m b₀ (D (-l))) g j :=
  congrFun (congrFun (pair_place (m:=m) a₀ b₀ D h) g) j

/-- The same contraction at the first place, including the expenditure
on the odd primes.  There is only one coboundary over the whole clock. -/
theorem ChargedLift.descends {Y:GI→W→+Geom m} {δ:R}
    (hy:ChargedLift χ M a T b e C D a₀ b₀ δ Y)
    (hret:∀g:G₂,twistedRes dyad a₀⁻¹ g∈cutGroup χ)
    (hr:∀g,b (twistedRes dyad a₀⁻¹ g)+s g=0)
    (hm:(m:k₂)≠0) (hl:(m:k₂)≠1) (ha:Wave e a) (hs:Hand s)
    (E:Board (m:k₂) s e) (hE:∀j,E.val j=branchAt m b₀ (D (-j)))
    (Y₀:G₂→Tangent W (m:k₂) e)
    (hY:∀g x,Weave.restrictAt dyad a₀⁻¹ Y g x=(Y₀ g x).val) :
    M.Descends hm hl ha hs T ((2:R)^C*δ) E Y₀ := by
  obtain ⟨w,hw,h⟩:=hy
  let w' : R→+Geom (m:k₂) := (twistedPoint dyad a₀⁻¹ m).comp w
  have hcap (x:R) : (2:ℕ)^e • w' x=0:=by
    change (2:ℕ)^e • twistedPoint dyad a₀⁻¹ m (w x) = 0
    rw [←map_nsmul,hw,map_zero]
  let v : Tangent R (m:k₂) e:=AddMonoidHom.mk' (fun t=>⟨w' t,hcap t⟩)
    (fun x y=>Subtype.ext (map_add w' x y))
  let Z : R→+(G₂→Tangent R (m:k₂) e) :=
    AddMonoidHom.mk' (fun c=>M.source a c E) (fun x y=>M.source_scaled a x y E)
  have hz : M.source a ((2:R)^C*δ) E=(2:ℕ)^C • M.source a δ E := by
    change Z _ = (2:ℕ)^C • Z δ
    rw [←map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨v,fun g=>?_⟩
  rw [hz,Pi.sub_apply]
  apply AddMonoidHom.ext
  intro t
  apply Subtype.ext
  change (2:ℕ)^C • (M.source a δ E g t).val - (Y₀ g (T t)).val =
    act (m:k₂) g (w' (a (s g)*t)) - w' t
  let Z' : Geom m→+Geom (m:k₂):=twistedPoint dyad a₀⁻¹ m
  have he:(Y₀ g (T t)).val=Z' (Y (twistedRes dyad a₀⁻¹ g) (T t)):=(hY g (T t)).symm
  rw [he]
  have hg : -(b (twistedRes dyad a₀⁻¹ g))=s g :=
    neg_eq_iff_add_eq_zero.mpr (hr g)
  rw [h _ (hret g),map_sub,map_sub,hg]
  have htw : Z' (act m (twistedRes dyad a₀⁻¹ g) (w (a (s g)*t))) =
      act (m:k₂) g (w' (a (s g)*t)) := twisted_action dyad a₀⁻¹ g (w (a (s g)*t))
  rw [htw]
  suffices hh: (2:ℕ)^C • (M.source a δ E g t).val =
      Z' (∑j,(PadicInt.toZModPow e (M.coeff (t*(δ*a j)))).val •
        ((2:ℕ)^C • shiftedPair m b (orient m a₀ b₀ D) (twistedRes dyad a₀⁻¹ g) j)) by
    rw [hh,sub_sub_cancel] <;> rfl
  rw [M.source_value,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_nsmul,map_nsmul]
  have hj:Z' (shiftedPair m b (orient m a₀ b₀ D) (twistedRes dyad a₀⁻¹ g) j) =
    shifted (m:k₂) s (fun r=>branchAt m b₀ (D (-r))) g j:=opposite_at hr D g j
  rw [hj,smul_comm]
  exact congrArg (fun u:I→Geom (m:k₂)=>
    (PadicInt.toZModPow e (M.coeff (t*(δ*a j)))).val •
      ((2:ℕ)^C • shifted (m:k₂) s u g j)) (funext hE)

theorem attach_at {Y:GI→W→+Geom m}
    (hret:∀g:G₂,twistedRes dyad a₀⁻¹ g∈cutGroup χ)
    (hr:∀g,b (twistedRes dyad a₀⁻¹ g)+s g=0)
    (hy:Weave.Thread (cutGroup χ) a' (-b) e Y)
    {J':Type} [Fintype J'] (B:Module.Basis J' O W)
    (hm:(m:k₂)≠0) (hl:(m:k₂)≠1) (ha':Wave e a') (hs:Hand s) :
    ∃Y₀:G₂→Tangent W (m:k₂) e,One (rotor hm hl ha' hs) Y₀ ∧
      ∀g x,Weave.restrictAt dyad a₀⁻¹ Y g x=(Y₀ g x).val := by
  let q:=twistedRes dyad a₀⁻¹
  let atY:=Weave.restrictAt dyad a₀⁻¹ Y
  have hh (g:G₂) (t:W) : (2:ℕ)^e • atY g t=0 := by
    change (2:ℕ)^e • twistedPoint dyad a₀⁻¹ m (Y (q g) t)=0
    rw [←map_nsmul,hy.apt _ (hret g),map_zero]
  let Y₀ (g:G₂):Tangent W (m:k₂) e:=AddMonoidHom.mk' (fun t=>⟨atY g t,hh g t⟩)
    (fun x y=>Subtype.ext (map_add (atY g) x y))
  refine ⟨Y₀,⟨fun g=>?_,fun g f=>?_⟩,fun _ _=>rfl⟩
  · have hn (j:J') : ∀ᶠ f in 𝓝 g, Y (q f) (B j)=Y (q g) (B j) :=
      (hy.near (B j)).pre q.continuous g
    filter_upwards [eventually_all.mpr hn] with f hf
    apply ReciprocalSums.EllipticCurves.Tower.Binary.Duo.unique B
    intro j
    apply Subtype.ext
    exact congrArg (twistedPoint dyad a₀⁻¹ m) (hf j)
  · apply AddMonoidHom.ext
    intro t
    apply Subtype.ext
    let Z' : Geom m→+Geom (m:k₂):=twistedPoint dyad a₀⁻¹ m
    change Z' (Y (q (g*f)) t)= Z' (Y (q g) t)+
      act (m:k₂) g (Z' (Y (q f) (a' (s g)*t)))
    have hg : -(b (q g))=s g := neg_eq_iff_add_eq_zero.mpr (hr g)
    erw [map_mul q g f,hy.law _ (hret g) _ (hret f),AddMonoidHom.add_apply,Weave.step_at,
      Pi.neg_apply,hg,map_add Z']
    exact congrArg (fun z:Geom (m:k₂)=>Z' (Y (q g) t)+z)
      (twisted_action dyad a₀⁻¹ g (Y (q f) (a' (s g)*t)))


section
variable {d:ℕ} {B:I→Geom (m:k₂)}
  {g:cutGroup χ→R→+Geom m}

/-- Losing digits modulo 2^d changes no action on a d-torsion element. -/
theorem shrink_digit {A:Type} [AddCommGroup A] {x:A} (hx:(2:ℕ)^d • x=0)
    (hd:d≤e) (c:O) :
    (PadicInt.toZModPow e c).val • x=(PadicInt.toZModPow d c).val • x := by
  have hh:=PadicInt.cast_toZModPow d e hd c
  rw [ZMod.cast_eq_val] at hh
  rw [←hh,ZMod.val_natCast]
  generalize (PadicInt.toZModPow e c).val = t
  nth_rw 1 [←Nat.mod_add_div t (2^d)]
  rw [add_smul,mul_comm (2^d),mul_smul,hx,smul_zero,add_zero]

theorem normalize_shift (r:ℕ) (g:GI) (j:I) :
    shiftedPair m b (orient m a₀ b₀ (fun j=>r • D j)) g j =
      r • shiftedPair m b (orient m a₀ b₀ D) g j := by
  change actHom m g (actHom m (a₀⁻¹*b₀) (r • D (-(j+b g)))) -
    actHom m (a₀⁻¹*b₀) (r • D (-j)) =
    r • (actHom m g (actHom m (a₀⁻¹*b₀) (D (-(j+b g)))) -
      actHom m (a₀⁻¹*b₀) (D (-j)))
  rw [map_nsmul,map_nsmul,map_nsmul,smul_sub]

theorem Dossier.lower (h:Dossier χ M a b e b₀ b₂ B g)
    (hmv:Motion (cutGroup χ) b) (hanti:Reflects χ b) (hs:χ b₀≠χ b₂)
    (hd:d≤e) : Dossier χ M a b d b₀ b₂ B ((2:ℕ)^(e-d) • g) := by
  obtain ⟨P,D,hD,hP,hB,hg⟩:=h
  let D' : I→Geom m:=fun j=>(2:ℕ)^(e-d) • D j
  have hD' (j:I) : (2:ℕ)^d • D' j=P j := by
    dsimp only [D']
    rw [←mul_smul,←pow_add,Nat.add_sub_of_le hd,hD]
  have ht:=cross_orient hmv hanti hs hD' hP
  refine ⟨P,D',hD',hP,hB,fun x t=>?_⟩
  change (2:ℕ)^(e-d) • g x t=_
  rw [hg,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _=>?_)
  rw [smul_comm,←shrink_digit (ht.apt _ x.property j) hd]
  exact congrArg (fun y:Geom m=>(PadicInt.toZModPow e (M.coeff (t*a j))).val • y)
    (normalize_shift (D:=D) (b:=-b) (a₀:=b₂) (b₀:=b₀) (2^(e-d)) x.val j).symm

theorem Dossier.brings (h:Dossier χ M a b e b₀ b₂ B g)
    (hmv:Motion (cutGroup χ) b) (hanti:Reflects χ b)
    (hb:χ b₀=χ a₀) (hs:χ a₀≠χ b₂)
    (hP:∀i,T (a i)=a' i) (C:ℕ) (δ:O)
    {μ:cutGroup χ→R} (hμ:∀x:cutGroup χ,μ x=a (b x.val))
    (w:R→+Geom m) (hw:∀t,(2:ℕ)^e • w t=0)
    {v:cutGroup χ→W→+Geom m}
    (hv:FiniteLine e (T ∘ μ) v)
    (hf:∀x:cutGroup χ,∀t:R,v x (T t)=
      g x (δ • t) - (move m x (w (μ x*t))-w t)) :
    ∃P D:I→Geom m,(∀j,(2:ℕ)^e • D j=P j) ∧
      (∀x∈cutGroup χ,∀j,act m x (P j)=P (j+b x)) ∧ B=branchAt m b₀ ∘ P ∧
      ∃Y:GI→W→+Geom m, Weave.Thread (cutGroup χ) a' (-b) e Y ∧
        ChargedLift χ M a T b e C D a₀ b₀ (algebraMap O R δ) Y := by
  obtain ⟨P,D,hD,hR,hB,hg⟩:=h
  have hQ:T ∘ μ=fun x:cutGroup χ=>a' (b x.val):=by
    funext x
    rw [Function.comp_apply,hμ,hP]
  rw [hQ] at hv
  refine ⟨P,D,hD,hR,hB,make_lift hanti hs hP M C _ w hw hv ?_⟩
  intro x t
  rw [hf,hμ,hg]
  congr 1
  refine Finset.sum_congr rfl (fun j _=>?_)
  rw [Algebra.smul_def,mul_comm (algebraMap O R δ),mul_assoc]

end
end ReciprocalSums.DescentCohomology.Braid
end

/-! The same signed clock through all precision and group fibres.
Descending the entire integral tape is what lets one reuse the high
valuation while paying for only the reduced coefficient dimension. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "DX" => ℕ×ℕ

variable {χ:Quad ℚ} {J R W:Type} [Fintype J] [CommRing R] [Algebra O R]
  [CommRing W] [Algebra O W] {u:Ultrafilter ℕ} {m:ℚ} {U:Axes (Geom m)}
  {r:ℕ→ℕ} {lam0:(DX→cutGroup χ)→R} {L:ℕ→cutGroup χ→R}
  {g:DX→cutGroup χ→R→+Geom m} {b e:ℕ} {a₀ b₀ b₂:GI}
  {H:ℕ→Type} [∀i,AddCommGroup (H i)] [∀i,Fintype (H i)]

theorem Tracks.reaches (tr:Tracks (twin r u) (fun j=>j.1+1) (L ∘ Prod.snd) g)
    (hlong:Tendsto r (u:Filter ℕ) atTop)
    (hl:∀x:DX→cutGroup χ,Near (twin r u) (fun i:DX=>L i.2 (x i)) (lam0 x))
    (hL:∀ᶠ i in (twin r u:Filter DX),Loc (L i.2) ∧
      ∀x y,(2:R)^(i.1+1) ∣ L i.2 (x*y)-L i.2 x*L i.2 y)
    (M:Dial J R) (P:R→+*W) (hs:Function.Surjective P)
    (c:R) (hk:∀t,P t=0 ↔ c∣t)
    (h:DX→cutGroup χ) (hh:lam0 h = -1)
    (h₀:∀x:DX→cutGroup χ,∀t:R,
      orientAt U (twin r u) h (register U (twin r u) (fun j=>j.1+1) g) (x,c*t)=0)
    (a:∀i,H i→R) (a':∀i,H i→W) (β:∀i,GI→H i)
    (B:∀i,H i→Geom (m:k₂))
    (hP:∀i j,P (a i j)=a' i j) (hb:χ b₀=χ a₀) (hc:χ a₀≠χ b₂)
    (hβ:∀ᶠ i in (u:Filter ℕ), Motion (cutGroup χ) (β i) ∧ Reflects χ (β i) ∧
      ∀x:cutGroup χ,L i x = a i (β i x.val))
    (hd:∀ᶠ i in (twin r u:Filter DX),
      Dossier χ M (a i.2) (β i.2) (i.1+1) b₀ b₂ (B i.2) (g i)) :
    let δ:O:=(TateImage.limit (twin r u) (overCut U χ) h + 1).det
    ∀C e:ℕ,∀ᶠ i in (u:Filter ℕ),∃P' D:H i→Geom m,
      (∀j,(2:ℕ)^e • D j=P' j) ∧
      (∀x∈cutGroup χ,∀j,act m x (P' j)=P' (j+β i x)) ∧ B i=branchAt m b₀ ∘ P' ∧
      ∃Y:GI→W→+Geom m,Weave.Thread (cutGroup χ) (a' i) (-(β i)) e Y ∧
        ChargedLift χ M (a i) P (β i) e C D a₀ b₀ (algebraMap O R δ) Y := by
  intro δ C e
  have ha:Tendsto (fun j:DX=>j.1+1) (twin r u:Filter DX) atTop:=
    tendsto_atTop_mono (fun _=>Nat.le_succ _) (twin_first hlong)
  let w:R→+V O:=rebate U (twin r u) h _ (tr.inside ha hl) 1
  have hw:=tr.descent ha hl hL M.b P hs c hk h hh h₀ e
  obtain ⟨j,hj⟩:=((twin_iff r u _).mp
    (((ha.eventually (eventually_ge_atTop e)).and hw).and hd)).exists
  filter_upwards [hβ,hj] with i hi hi'
  rcases hi' with ⟨⟨ej,v,hv,hv'⟩,hgi⟩
  have hlo:=hgi.lower hi.1 hi.2.1 (fun h=>hc (hb.symm.trans h)) ej
  exact hlo.brings hi.1 hi.2.1 hb hc (hP i) C δ hi.2.2 ((slot U e).comp w)
    (fun t=>slot_tors U e _) hv hv'


theorem synced (a:∀i,H i→R) (β:∀i,GI→H i)
    (hβ:∀ᶠ i in (u:Filter ℕ),Motion (cutGroup χ) (β i) ∧ Reflects χ (β i) ∧
      ∀x:cutGroup χ,L i x = a i (β i x.val))
    (hw:∀e:ℕ,∀ᶠ i in (u:Filter ℕ),Wave e (a i)) :
    ∀ᶠ i in (twin r u:Filter DX),Loc (L i.2) ∧
      ∀ x y,(2:R)^(i.1+1) ∣ L i.2 (x*y)-L i.2 x*L i.2 y := by
  apply (twin_iff r u _).mpr
  refine Eventually.of_forall fun j=>?_
  filter_upwards [hβ,hw (r j + 1)] with i hi h
  refine ⟨fun x=>?_,fun x y=>?_⟩
  · filter_upwards [((hi.1.near.pre continuous_subtype_val) x)] with y hy
    rw [hi.2.2,hi.2.2]
    exact congrArg (a i) hy
  · rw [hi.2.2,hi.2.2,hi.2.2,Subgroup.coe_mul,hi.1.plus _ x.property _ y.property]
    exact h.shift _ _


end ReciprocalSums.DescentCohomology.Shore
end
