module

public import Erdos867Upper.Cert1.Data

@[expose] public section

open Finset
namespace LTS.Cert867

theorem valid1_0 : block compatible1 0 32 := by decide +kernel
theorem valid1_1 : block compatible1 32 32 := by decide +kernel
theorem valid1_2 : block compatible1 64 32 := by decide +kernel
theorem valid1_3 : block compatible1 96 32 := by decide +kernel
theorem valid1_4 : block compatible1 128 32 := by decide +kernel
theorem valid1_5 : block compatible1 160 32 := by decide +kernel
theorem valid1_6 : block compatible1 192 32 := by decide +kernel
theorem valid1_7 : block compatible1 224 32 := by decide +kernel
theorem valid1_8 : block compatible1 256 32 := by decide +kernel
theorem valid1_9 : block compatible1 288 32 := by decide +kernel
theorem valid1_10 : block compatible1 320 32 := by decide +kernel
theorem valid1_11 : block compatible1 352 32 := by decide +kernel
theorem valid1_12 : block compatible1 384 32 := by decide +kernel
theorem valid1_13 : block compatible1 416 32 := by decide +kernel
theorem valid1_14 : block compatible1 448 32 := by decide +kernel
theorem valid1_15 : block compatible1 480 32 := by decide +kernel
theorem valid1_16 : block compatible1 512 32 := by decide +kernel
theorem valid1_17 : block compatible1 544 32 := by decide +kernel
theorem valid1_18 : block compatible1 576 32 := by decide +kernel
theorem valid1_19 : block compatible1 608 32 := by decide +kernel
theorem valid1_20 : block compatible1 640 32 := by decide +kernel
theorem valid1_21 : block compatible1 672 32 := by decide +kernel
theorem valid1_22 : block compatible1 704 32 := by decide +kernel
theorem valid1_23 : block compatible1 736 32 := by decide +kernel
theorem valid1_24 : block compatible1 768 32 := by decide +kernel
theorem valid1_25 : block compatible1 800 32 := by decide +kernel
theorem valid1_26 : block compatible1 832 32 := by decide +kernel
theorem valid1_27 : block compatible1 864 32 := by decide +kernel
theorem valid1_28 : block compatible1 896 32 := by decide +kernel
theorem valid1_29 : block compatible1 928 32 := by decide +kernel
theorem valid1_30 : block compatible1 960 32 := by decide +kernel
theorem valid1_31 : block compatible1 992 32 := by decide +kernel
theorem valid1_32 : block compatible1 1024 32 := by decide +kernel
theorem valid1_33 : block compatible1 1056 32 := by decide +kernel
theorem valid1_34 : block compatible1 1088 32 := by decide +kernel
theorem valid1_35 : block compatible1 1120 32 := by decide +kernel
theorem valid1_36 : block compatible1 1152 32 := by decide +kernel
theorem valid1_37 : block compatible1 1184 32 := by decide +kernel
theorem valid1_38 : block compatible1 1216 32 := by decide +kernel
theorem valid1_39 : block compatible1 1248 32 := by decide +kernel
theorem valid1_40 : block compatible1 1280 32 := by decide +kernel
theorem valid1_41 : block compatible1 1312 32 := by decide +kernel
theorem valid1_42 : block compatible1 1344 32 := by decide +kernel
theorem valid1_43 : block compatible1 1376 32 := by decide +kernel
theorem valid1_44 : block compatible1 1408 32 := by decide +kernel
theorem valid1_45 : block compatible1 1440 32 := by decide +kernel
theorem valid1_46 : block compatible1 1472 32 := by decide +kernel
theorem valid1_47 : block compatible1 1504 32 := by decide +kernel
theorem valid1_48 : block compatible1 1536 32 := by decide +kernel
theorem valid1_49 : block compatible1 1568 32 := by decide +kernel
theorem valid1_50 : block compatible1 1600 32 := by decide +kernel
theorem valid1_51 : block compatible1 1632 32 := by decide +kernel
theorem valid1_52 : block compatible1 1664 32 := by decide +kernel
theorem valid1_53 : block compatible1 1696 32 := by decide +kernel
theorem valid1_54 : block compatible1 1728 32 := by decide +kernel
theorem valid1_55 : block compatible1 1760 32 := by decide +kernel
theorem valid1_56 : block compatible1 1792 32 := by decide +kernel
theorem valid1_57 : block compatible1 1824 32 := by decide +kernel
theorem valid1_58 : block compatible1 1856 32 := by decide +kernel
theorem valid1_59 : block compatible1 1888 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem base_valid1 : block compatible1 0 1889 :=
  (@block_union _ 0 960 929 (@block_union _ 0 480 480 (@block_union _ 0 224 256 (@block_union _ 0 96 128 (@block_union _ 0 32 64 valid1_0 (@block_union _ 32 32 32 valid1_1 valid1_2)) (@block_union _ 96 64 64 (@block_union _ 96 32 32 valid1_3 valid1_4) (@block_union _ 160 32 32 valid1_5 valid1_6))) (@block_union _ 224 128 128 (@block_union _ 224 64 64 (@block_union _ 224 32 32 valid1_7 valid1_8) (@block_union _ 288 32 32 valid1_9 valid1_10)) (@block_union _ 352 64 64 (@block_union _ 352 32 32 valid1_11 valid1_12) (@block_union _ 416 32 32 valid1_13 valid1_14)))) (@block_union _ 480 224 256 (@block_union _ 480 96 128 (@block_union _ 480 32 64 valid1_15 (@block_union _ 512 32 32 valid1_16 valid1_17)) (@block_union _ 576 64 64 (@block_union _ 576 32 32 valid1_18 valid1_19) (@block_union _ 640 32 32 valid1_20 valid1_21))) (@block_union _ 704 128 128 (@block_union _ 704 64 64 (@block_union _ 704 32 32 valid1_22 valid1_23) (@block_union _ 768 32 32 valid1_24 valid1_25)) (@block_union _ 832 64 64 (@block_union _ 832 32 32 valid1_26 valid1_27) (@block_union _ 896 32 32 valid1_28 valid1_29))))) (@block_union _ 960 480 449 (@block_union _ 960 224 256 (@block_union _ 960 96 128 (@block_union _ 960 32 64 valid1_30 (@block_union _ 992 32 32 valid1_31 valid1_32)) (@block_union _ 1056 64 64 (@block_union _ 1056 32 32 valid1_33 valid1_34) (@block_union _ 1120 32 32 valid1_35 valid1_36))) (@block_union _ 1184 128 128 (@block_union _ 1184 64 64 (@block_union _ 1184 32 32 valid1_37 valid1_38) (@block_union _ 1248 32 32 valid1_39 valid1_40)) (@block_union _ 1312 64 64 (@block_union _ 1312 32 32 valid1_41 valid1_42) (@block_union _ 1376 32 32 valid1_43 valid1_44)))) (@block_union _ 1440 224 225 (@block_union _ 1440 96 128 (@block_union _ 1440 32 64 valid1_45 (@block_union _ 1472 32 32 valid1_46 valid1_47)) (@block_union _ 1536 64 64 (@block_union _ 1536 32 32 valid1_48 valid1_49) (@block_union _ 1600 32 32 valid1_50 valid1_51))) (@block_union _ 1664 128 97 (@block_union _ 1664 64 64 (@block_union _ 1664 32 32 valid1_52 valid1_53) (@block_union _ 1728 32 32 valid1_54 valid1_55)) (@block_union _ 1792 64 33 (@block_union _ 1792 32 32 valid1_56 valid1_57) (@block_union _ 1856 32 1 valid1_58 valid1_59))))))

end LTS.Cert867
