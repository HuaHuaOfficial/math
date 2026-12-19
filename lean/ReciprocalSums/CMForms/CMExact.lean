import ReciprocalSums.CMForms.CMTransfer
import ReciprocalSums.Diophantine.CutField
import ReciprocalSums.Descent.Order

/-! The ambiguity of the sign is resolved simultaneously
on the whole torsion grid. Dividing geometric inputs by two then
recovers the action of the generator of the original order. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Diophantine.Division
open ReciprocalSums.Selmer ReciprocalSums.Frobenius PeriodPair
open scoped Classical
variable {L M P Q : PeriodPair} {a b c d α : ℂ} {ι η : AA →+* ℂ}
    {m : AA} {N : ℕ}
variable {D:Mark L a b} {h:ι m=WP.lam L a b} {E:Mark M c d}
    {e:η m=WP.lam M c d} {ω : ℂ}

theorem divide_n (hn:0<N) (u:grid L) : ∃ v:grid L,N • v=u := by
  obtain ⟨k,hk,hu⟩ := u.property
  have he : N • ((u:ℂ)/N)=(u:ℂ) := by
    rw [nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact ⟨⟨(u:ℂ)/N,k*N,Nat.mul_pos hk hn,by rw [mul_smul,he];exact hu⟩,
    Subtype.ext he⟩

theorem partner (D:Mark L a b) (h:ι m=WP.lam L a b) (E:Mark M c d)
    (e:η m=WP.lam M c d) (u:grid L) :
    ∃v:grid M,D.table ι h u=E.table η e v := by
  let A : Frame η M c d := ⟨E,m,e⟩
  obtain ⟨k,hk,hu⟩ := u.property
  obtain ⟨v,hv⟩ := A.hit hk (D.table ι h u) ((D.order ι h u k).mpr hu)
  exact ⟨v,hv.symm⟩

theorem quadratic (hs : ∀z∈L.lattice,α*z∈L.lattice)
    (he:α^2= -(N:ℂ)+4*α) (u:grid L) :
    grid_mul hs (grid_mul hs u)=(4:ℕ) • grid_mul hs u-N • u := by
  apply Subtype.ext
  change α*(α*(u:ℂ)) = (4:ℕ) • (α*(u:ℂ))-N • (u:ℂ)
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  linear_combination (u:ℂ)*he

theorem resolve (hn:0<N) (he:α^2= -(N:ℂ)+4*α)
    (hs : ∀z∈L.lattice,α*z∈L.lattice) (ht:∀z∈M.lattice,α*z∈M.lattice)
    (sign : ∀ u:grid L,∀ v:grid M, D.table ι h u=E.table η e v →
      D.table ι h (grid_mul hs u)=E.table η e (grid_mul ht v) ∨
      D.table ι h (grid_mul hs u)= -E.table η e (grid_mul ht v)) :
    ∀ u:grid L,∀ v:grid M, D.table ι h u=E.table η e v →
      D.table ι h (grid_mul hs u)=E.table η e (grid_mul ht v) := by
  by_contra! hh
  obtain ⟨x,y,hxy,hne⟩ := hh
  have neg (u:grid L) (v:grid M) (hu : D.table ι h u=E.table η e v) :
      D.table ι h (grid_mul hs u)= -E.table η e (grid_mul ht v) := by
    have hm := (sign x y hxy).resolve_left hne
    have heq := sign (x+u) (y+v) (by rw [map_add,map_add,hxy,hu])
    simp only [map_add] at heq
    rcases heq with hp|hp
    · have ht' := (sign u v hu).resolve_left
        (fun hz => hne (add_right_cancel (hp.trans (by rw [hz]))))
      exact ht'
    · rw [hm,neg_add] at hp
      exact add_left_cancel hp
  have h₈ (u:grid L) : (8:ℕ) • D.table ι h (grid_mul hs u)=0 := by
    obtain ⟨v,hv⟩ := partner D h E e u
    have hu := neg u v hv
    have hu' := neg (grid_mul hs u) (-(grid_mul ht v)) (by rw [map_neg]; exact hu)
    rw [map_neg,map_neg,neg_neg,quadratic hs he,quadratic ht he,
      map_sub,map_sub,map_nsmul,map_nsmul,map_nsmul,map_nsmul,hv] at hu'
    simp only [sub_eq_add_neg] at hu'
    have hp := add_right_cancel hu'
    rw [show (8:ℕ)=4+4 by rfl,add_smul]
    exact (congrArg (fun w => (4:ℕ) • D.table ι h (grid_mul hs u) + w) hp).trans (by
      rw [hu,smul_neg,neg_add_cancel])
  have hz (u:grid L) : D.table ι h (grid_mul hs u)=0 := by
    obtain ⟨w,rfl⟩ := divide_n (N:=8) (by decide) u
    rw [map_nsmul,map_nsmul,h₈]
  have htot (u:grid L) : D.table ι h u=0 := by
    obtain ⟨w,rfl⟩ := divide_n hn u
    have hw := hz (grid_mul hs w)
    rw [quadratic hs he,map_sub,map_nsmul,hz,smul_zero,zero_sub,neg_eq_zero] at hw
    exact hw
  let t:grid L := ⟨a,2,by decide,by rw [two_smul];exact D.ta⟩
  exact D.ha ((D.zero ι h t).mp (htot t))

/-- Recover the action of α itself on every matched pair. -/
theorem transport (D:Mark L a b) (h:ι m=WP.lam L a b) (E:Mark M c d)
    (e:η m=WP.lam M c d) (ho:Odd N) (ha:α≠0) (he: α^2= -(N:ℂ)+4*α)
    (H:∀z∈L.lattice,α*z∈L.lattice) (ha₁:α*a-a∈L.lattice) (ha₂:α*b-b∈L.lattice)
    (fix:∀u:AA,ι u=α^2 → η u=α^2) :
    ∃ K:∀z∈M.lattice,α*z∈M.lattice, ∀ u:grid L,∀v:grid M,
      D.table ι h u=E.table η e v →
      D.table ι h (grid_mul H u)=E.table η e (grid_mul K v) := by
  obtain ⟨J,inst,fin,P,F,⟨r⟩⟩ := build D h ho ha he H ha₁ ha₂
  let := Fintype.ofFinite J
  obtain ⟨Q,⟨t⟩⟩ := r.copy ha E e fix
  exact ⟨t.stable,resolve ho.pos he H t.stable (fun _ _ => r.sign t ha)⟩

/-- Saturation works even for the 2-part: first read the whole
two-torsion, then divide in the *domain*, not in the target group. -/
theorem saturate {r:ℤ} (ha : α = (r:ℂ)+2*ω)
    (hs : ∀z∈L.lattice,α*z∈L.lattice) (ht:∀z∈M.lattice,α*z∈M.lattice)
    (hw : ∀z∈L.lattice,ω*z∈L.lattice)
    (move : ∀ u:grid L,∀ v:grid M, D.table ι h u=E.table η e v →
      D.table ι h (grid_mul hs u)=E.table η e (grid_mul ht v)) :
    ∃ K:∀z∈M.lattice,ω*z∈M.lattice, ∀u:grid L,∀v:grid M,
      D.table ι h u=E.table η e v →
      D.table ι h (grid_mul hw u)=E.table η e (grid_mul K v) := by
  have hu (u:grid L) : grid_mul hs u - r • u=grid_mul hw ((2:ℕ) • u) := by
    apply Subtype.ext
    change α*(u:ℂ)-r • (u:ℂ)=ω*((2:ℕ) • (u:ℂ))
    rw [ha,zsmul_eq_mul,nsmul_eq_mul]; push_cast; ring
  have K : ∀z∈M.lattice,ω*z∈M.lattice := by
    intro z hz
    have h₂ : (2:ℕ) • (z/2)=z := by rw [nsmul_eq_mul];push_cast;ring
    let v : grid M := ⟨z/2,2,by decide,by rwa [h₂]⟩
    obtain ⟨u,hv⟩ := partner E e D h v
    have hx : (2:ℕ) • (u:ℂ) ∈ L.lattice := by
      rw [←D.order ι h,←hv]
      exact (E.order η e v 2).mpr (show (2:ℕ) • (z/2)∈M.lattice by rwa [h₂])
    have hz₀ : D.table ι h (grid_mul hw ((2:ℕ) • u))=0 :=
      (D.zero ι h _).mpr (hw _ hx)
    rw [←hu,map_sub,map_zsmul,move _ _ hv.symm,←hv,←map_zsmul,←map_sub] at hz₀
    have hf := (E.zero η e _).mp hz₀
    change α*(z/2) - r • (z/2)∈M.lattice at hf
    rw [show α*(z/2) - r • (z/2)=ω*z by rw [ha,zsmul_eq_mul]; ring] at hf
    exact hf
  refine ⟨K,?_⟩
  intro u v hv
  obtain ⟨s,rfl⟩ := divide_n (N:=2) (by decide) u
  obtain ⟨t,he⟩ := partner D h E e s
  have ht' : grid_mul ht t - r • t=grid_mul K ((2:ℕ) • t) := by
    apply Subtype.ext
    change α*(t:ℂ)-r • (t:ℂ)=ω*((2:ℕ) • (t:ℂ))
    rw [ha,zsmul_eq_mul,nsmul_eq_mul]; push_cast; ring
  have htv : E.table η e ((2:ℕ) • t)=E.table η e v := by
    rw [map_nsmul,←he,←map_nsmul,hv]
  rw [←hu,map_sub,map_zsmul,move _ _ he,he,←map_zsmul,←map_sub,ht']
  exact (E.residue η e _ _).mpr (by
    change ω*(((2:ℕ) • t:grid M):ℂ) - ω*(v:ℂ)∈M.lattice
    rw [←mul_sub]
    exact K _ ((E.residue η e _ _).mp htv))

end ReciprocalSums.ComplexMultiplication.Analytic.Transfer
end

/-! A genuine element of the index-two cut group acts
on exactly the same CM torsion grids. Both orientations and all n
are treated by a single algebraic identity; the incoming lattice is
not required to be principal. No class-field reciprocity or choice
of Frobenius is assumed in this argument. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.Selmer ReciprocalSums.Frobenius PeriodPair
open scoped Classical
variable {L M : PeriodPair} {a b c d α ω : ℂ}
    {ι₀ η : AA →+* ℂ} {m : AA} {p N : ℕ} {χ : Quad ℚ}
    {A : Type} [CommRing A] {f:Form p N}

def Acts (o:Oriented A f) (L:PeriodPair) : Prop :=
  ∀ x:A,∀z∈L.lattice,o.i x*z∈L.lattice

theorem extend (o:Oriented A f) (D:Mark L a b) (h:ι₀ m=WP.lam L a b) (E:Mark M c d)
    (e:η m=WP.lam M c d) (H:Acts o L)
    (K:∀z∈M.lattice,o.i o.root*z∈M.lattice)
    (he:∀u:grid L,∀v:grid M,D.table ι₀ h u=E.table η e v →
        D.table ι₀ h (grid_mul (H o.root) u)=E.table η e (grid_mul K v)) :
    ∃ HM:Acts o M,∀u:grid L,∀v:grid M,D.table ι₀ h u=E.table η e v →
      ∀ x:A,D.table ι₀ h (grid_mul (H x) u)=E.table η e (grid_mul (HM x) v) := by
  have HM : Acts o M := by
    intro x z hz
    obtain ⟨s,t,rfl⟩ := o.coords x
    simp only [map_add,map_mul,map_intCast,add_mul,mul_assoc]
    rw [←zsmul_eq_mul,←zsmul_eq_mul]
    exact M.lattice.add_mem (M.lattice.smul_mem s hz) (M.lattice.smul_mem t (K _ hz))
  refine ⟨HM,?_⟩
  intro u v hu x
  obtain ⟨s,t,rfl⟩ := o.coords x
  have left : grid_mul (H ((s:A)+t*o.root)) u = s • u+t • grid_mul (H o.root) u := by
    apply Subtype.ext
    change o.i ((s:A)+t*o.root)*(u:ℂ)= s • (u:ℂ)+t • (o.i o.root*(u:ℂ))
    rw [map_add,map_mul,map_intCast,map_intCast,zsmul_eq_mul,zsmul_eq_mul]
    ring
  have right : grid_mul (HM ((s:A)+t*o.root)) v = s • v+t • grid_mul K v := by
    apply Subtype.ext
    change o.i ((s:A)+t*o.root)*(v:ℂ)= s • (v:ℂ)+t • (o.i o.root*(v:ℂ))
    rw [map_add,map_mul,map_intCast,map_intCast,zsmul_eq_mul,zsmul_eq_mul]
    ring
  rw [left,right,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zsmul,hu,he u v hu]

theorem cut_scale (o:Oriented A f) (hχ:Cuts (-(p:ℚ)) χ) (g:cutGroup χ)
    (ι₀ : AA →+* ℂ) (u:AA)
    (hu : ι₀ u=(2+(2*o.i o.root+f.b))^2) : ι₀ (g.val u)=(2+(2*o.i o.root+f.b))^2 := by
  let y := (u+(p:AA)-4)/4
  have hg : (2*o.i o.root+f.b)^2= -(p:ℂ) := by
    simpa [map_ofNat] using congrArg o.i o.discr
  have hy : ι₀ y=2*o.i o.root+f.b := by
    simp only [y,map_div₀,map_sub,map_add,map_natCast,map_ofNat,hu]
    linear_combination hg/4
  have hy' : y^2=ReciprocalSums.Selmer.ι ℚ (-(p:ℚ)) := by
    apply ι₀.injective
    rw [map_pow,hy,hg,map_neg,map_natCast,map_neg,map_natCast]
  have ht : g.val y=y := by
    rw [hχ.action hy',show χ g.val=1 from g.property,ReciprocalSums.Selmer.sign_one,one_mul]
  have h₁ : g.val u=u := by
    simp only [y,map_div₀,map_sub,map_add,map_natCast,map_ofNat] at ht
    linear_combination 4*ht
  rwa [h₁]

theorem integral_action (o:Oriented A f) (D:Mark L a b) (h:ι₀ m=WP.lam L a b)
    (E:Mark M c d) (e:η m=WP.lam M c d) (H:Acts o L) (hp:Odd p)
    (fix:∀u:AA,ι₀ u=(2+(2*o.i o.root+f.b))^2 → η u=(2+(2*o.i o.root+f.b))^2) :
    ∃ HM:Acts o M,∀u:grid L,∀v:grid M,D.table ι₀ h u=E.table η e v →
      ∀ x:A,D.table ι₀ h (grid_mul (H x) u)=E.table η e (grid_mul (HM x) v) := by
  let α:ℂ := 2+(2*o.i o.root+f.b)
  have ht : (2*o.i o.root+f.b)^2= -(p:ℂ) := by simpa [map_ofNat] using congrArg o.i o.discr
  have he : α^2= -((p+4:ℕ):ℂ)+4*α := by unfold α;push_cast;linear_combination ht
  have ha : α≠0 := by
    intro h0
    have hh : ((p+4:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h0,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] at he
    exact hh (neg_eq_zero.mp he.symm)
  have hb : Odd f.b := by
    have hh : Odd (f.b^2) := by
      have eq := f.discr
      rw [mul_assoc 4] at eq
      rw [Nat.odd_iff] at hp ⊢
      omega
    exact (Nat.odd_pow_iff (by decide : (2:ℕ)≠0)).mp hh
  have ho : Odd (p+4) := hp.add_even (by decide)
  have hα : ∀z∈L.lattice,α*z∈L.lattice := by
    intro z hz
    simpa only [map_add,map_mul,map_ofNat,map_natCast] using H (2+(2*o.root+f.b)) z hz
  have hm (z:ℂ) (hz:z+z∈L.lattice) : α*z-z∈L.lattice := by
    obtain ⟨k,hk⟩ := hb
    have eq : α*z-z=o.i ((k:A)+1+o.root)*(z+z) := by
      unfold α
      rw [hk,map_add,map_add,map_natCast,map_one]
      push_cast
      ring
    exact eq.symm ▸ H _ _ hz
  obtain ⟨K,hK⟩ := transport D h E e ho ha he hα (hm _ D.ta) (hm _ D.tb) fix
  have hr : α=((2+(f.b:ℤ):ℤ):ℂ)+2*o.i o.root := by unfold α;push_cast;ring
  obtain ⟨K',hK'⟩ := saturate hr hα K (H o.root) hK
  exact extend o D h E e H K' hK'


/-- Every element of the cut subgroup has an actual linear transport.
Neither a class-group action nor any orbit assumption is used. -/
theorem conjugate (o:Oriented A f) (B:Frame ι₀ L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (g:cutGroup χ) (H:Acts o L) :
    ∃ (M:PeriodPair) (c d:ℂ) (C:Frame ι₀ M c d) (eg:g.val B.μ=C.μ) (HM:Acts o M),
      (∀ u:grid L,∃v:grid M,onPoints g.val.toRingHom eg (B.D.table ι₀ B.eq u)=C.D.table ι₀ C.eq v) ∧
      (∀ v:grid M,∃u:grid L,onPoints g.val.toRingHom eg (B.D.table ι₀ B.eq u)=C.D.table ι₀ C.eq v) ∧
      (∀ u:grid L,∀v:grid M,onPoints g.val.toRingHom eg (B.D.table ι₀ B.eq u)=C.D.table ι₀ C.eq v →
        ∀x:A,onPoints g.val.toRingHom eg (B.D.table ι₀ B.eq (grid_mul (H x) u)) =
          C.D.table ι₀ C.eq (grid_mul (HM x) v)) := by
  let ρ := ι₀.comp g.val.toRingHom
  obtain ⟨M,c,d,D,hd⟩ := B.D.another B.eq ρ
  obtain ⟨HM,move⟩ := integral_action o B.D B.eq D hd H hp (cut_scale o hχ g ι₀)
  let C : Frame ι₀ M c d := ⟨D,g.val B.μ,hd⟩
  have eg : g.val B.μ=C.μ := rfl
  have eval (P:Points B.μ) : onPoints ι₀ C.eq (onPoints g.val.toRingHom eg P) =
      onPoints ρ hd P := by cases P <;> rfl
  have exchange (P:Points B.μ) (v:grid M) :
      onPoints g.val.toRingHom eg P=C.D.table ι₀ C.eq v ↔ P=D.table ρ hd v := by
    rw [←(onPoints_injective ι₀ C.eq).eq_iff,eval,C.D.square,
      ←show onPoints ρ hd P=onPoints ρ hd (D.table ρ hd v) ↔ P=D.table ρ hd v from
        (onPoints_injective ρ hd).eq_iff,D.square]
  refine ⟨M,c,d,C,eg,HM,?_,?_,?_⟩
  · intro u
    obtain ⟨v,hv⟩ := partner B.D B.eq D hd u
    exact ⟨v,(exchange _ _).mpr hv⟩
  · intro v
    obtain ⟨u,hu⟩ := partner D hd B.D B.eq v
    exact ⟨u,(exchange _ _).mpr hu.symm⟩
  · intro u v hv x
    exact (exchange _ _).mpr (move u v ((exchange _ _).mp hv) x)

end ReciprocalSums.ComplexMultiplication.Analytic.Transfer
end
