import Bank

namespace Words6
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

def w0 : Template := ⟨(fun i => match i.val with
  | 0 => triple 11 90 128
  | 1 => triple 21 84 145
  | 2 => triple 28 63 138
  | 3 => triple 32 96 122
  | 4 => triple 39 80 114
  | _ => triple 49 72 133
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 10 12 91⟩,
    ⟨2,triple 20 22 85⟩,
    ⟨3,triple 83 92 147⟩,
    ⟨4,triple 27 29 64⟩,
    ⟨5,triple 36 127 142⟩,
    ⟨6,triple 4 34 131⟩,
    ⟨7,triple 8 35 126⟩,
    ⟨8,triple 31 33 97⟩,
    ⟨9,triple 89 103 129⟩,
    ⟨12,triple 23 41 115⟩,
    ⟨13,triple 47 121 143⟩,
    ⟨14,triple 15 42 116⟩,
    ⟨15,triple 45 118 148⟩,
    ⟨16,triple 38 40 81⟩,
    ⟨17,triple 78 95 137⟩,
    ⟨18,triple 77 86 149⟩,
    ⟨19,triple 5 76 93⟩,
    ⟨24,triple 79 105 123⟩,
    ⟨25,triple 71 112 130⟩,
    ⟨26,triple 13 74 98⟩,
    ⟨27,triple 75 107 146⟩,
    ⟨28,triple 25 43 104⟩,
    ⟨30,triple 18 44 109⟩,
    ⟨31,triple 9 46 110⟩,
    ⟨32,triple 48 50 73⟩,
    ⟨33,triple 67 124 134⟩,
    ⟨36,triple 52 132 139⟩,
    ⟨37,triple 60 125 140⟩,
    ⟨41,triple 61 119 135⟩,
    ⟨45,triple 55 120 141⟩,
    ⟨47,triple 6 53 117⟩,
    ⟨48,triple 37 65 82⟩,
    ⟨50,triple 16 68 94⟩,
    ⟨52,triple 26 56 87⟩,
    ⟨54,triple 19 62 88⟩,
    ⟨56,triple 30 51 99⟩,
    ⟨57,triple 70 111 136⟩,
    ⟨58,triple 14 66 100⟩,
    ⟨59,triple 7 69 102⟩,
    ⟨60,triple 24 59 101⟩,
    ⟨61,triple 57 113 144⟩,
    ⟨62,triple 17 54 108⟩,
    ⟨63,triple 3 58 106⟩
  ]⟩
theorem w0_ok : Real (supp w0) := template_ok _ (by decide +kernel)

def w1 : Template := ⟨(fun i => match i.val with
  | 0 => triple 15 94 131
  | 1 => triple 24 89 144
  | 2 => triple 31 70 139
  | 3 => triple 37 101 126
  | 4 => triple 43 83 122
  | _ => triple 49 77 135
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 14 16 95⟩,
    ⟨2,triple 23 25 90⟩,
    ⟨3,triple 5 87 96⟩,
    ⟨4,triple 30 32 71⟩,
    ⟨6,triple 4 51 138⟩,
    ⟨7,triple 13 33 120⟩,
    ⟨8,triple 36 38 102⟩,
    ⟨9,triple 88 112 132⟩,
    ⟨11,triple 86 107 145⟩,
    ⟨12,triple 28 39 113⟩,
    ⟨14,triple 19 40 115⟩,
    ⟨15,triple 11 41 118⟩,
    ⟨16,triple 42 44 84⟩,
    ⟨18,triple 17 81 91⟩,
    ⟨19,triple 6 82 97⟩,
    ⟨24,triple 69 121 127⟩,
    ⟨25,triple 76 119 133⟩,
    ⟨27,triple 80 108 146⟩,
    ⟨28,triple 26 45 109⟩,
    ⟨30,triple 20 46 105⟩,
    ⟨31,triple 9 47 116⟩,
    ⟨32,triple 48 50 78⟩,
    ⟨33,triple 66 130 136⟩,
    ⟨36,triple 22 63 79⟩,
    ⟨37,triple 65 128 140⟩,
    ⟨38,triple 52 134 147⟩,
    ⟨39,triple 54 129 148⟩,
    ⟨41,triple 67 124 137⟩,
    ⟨45,triple 58 125 142⟩,
    ⟨47,triple 7 55 123⟩,
    ⟨48,triple 35 59 85⟩,
    ⟨50,triple 10 75 92⟩,
    ⟨51,triple 8 73 98⟩,
    ⟨52,triple 29 60 93⟩,
    ⟨54,triple 21 61 99⟩,
    ⟨55,triple 12 62 100⟩,
    ⟨56,triple 34 53 103⟩,
    ⟨57,triple 74 114 141⟩,
    ⟨59,triple 72 110 149⟩,
    ⟨60,triple 27 56 104⟩,
    ⟨61,triple 68 117 143⟩,
    ⟨62,triple 18 57 111⟩,
    ⟨63,triple 3 64 106⟩
  ]⟩
theorem w1_ok : Real (supp w1) := template_ok _ (by decide +kernel)

def w2 : Template := ⟨(fun i => match i.val with
  | 0 => triple 13 89 127
  | 1 => triple 20 83 145
  | 2 => triple 27 67 137
  | 3 => triple 31 100 121
  | 4 => triple 41 79 115
  | _ => triple 49 73 131
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 12 14 90⟩,
    ⟨2,triple 19 21 84⟩,
    ⟨3,triple 4 82 91⟩,
    ⟨4,triple 26 28 68⟩,
    ⟨5,triple 35 126 140⟩,
    ⟨6,triple 33 136 146⟩,
    ⟨7,triple 7 29 125⟩,
    ⟨8,triple 30 32 101⟩,
    ⟨9,triple 88 103 128⟩,
    ⟨12,triple 22 34 116⟩,
    ⟨13,triple 38 120 142⟩,
    ⟨14,triple 18 36 106⟩,
    ⟨15,triple 37 119 148⟩,
    ⟨16,triple 40 42 80⟩,
    ⟨17,triple 78 97 129⟩,
    ⟨18,triple 6 77 86⟩,
    ⟨19,triple 5 76 92⟩,
    ⟨20,triple 25 44 93⟩,
    ⟨24,triple 72 108 122⟩,
    ⟨25,triple 63 112 130⟩,
    ⟨28,triple 24 43 104⟩,
    ⟨29,triple 47 113 143⟩,
    ⟨30,triple 16 45 105⟩,
    ⟨31,triple 8 46 111⟩,
    ⟨32,triple 48 50 74⟩,
    ⟨33,triple 59 123 132⟩,
    ⟨36,triple 11 66 75⟩,
    ⟨37,triple 53 124 138⟩,
    ⟨41,triple 60 117 133⟩,
    ⟨45,triple 54 118 139⟩,
    ⟨48,triple 39 58 85⟩,
    ⟨49,triple 71 98 134⟩,
    ⟨50,triple 9 69 87⟩,
    ⟨51,triple 70 94 147⟩,
    ⟨52,triple 10 64 81⟩,
    ⟨53,triple 65 99 144⟩,
    ⟨54,triple 17 55 95⟩,
    ⟨55,triple 61 96 149⟩,
    ⟨57,triple 56 114 135⟩,
    ⟨60,triple 23 51 102⟩,
    ⟨61,triple 62 107 141⟩,
    ⟨62,triple 15 52 110⟩,
    ⟨63,triple 3 57 109⟩
  ]⟩
theorem w2_ok : Real (supp w2) := template_ok _ (by decide +kernel)

def w3 : Template := ⟨(fun i => match i.val with
  | 0 => triple 9 92 128
  | 1 => triple 24 88 139
  | 2 => triple 30 63 136
  | 3 => triple 34 97 121
  | 4 => triple 40 81 116
  | _ => triple 50 73 132
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 8 10 93⟩,
    ⟨2,triple 23 25 89⟩,
    ⟨3,triple 7 26 127⟩,
    ⟨4,triple 29 31 64⟩,
    ⟨6,triple 42 135 141⟩,
    ⟨7,triple 32 115 149⟩,
    ⟨8,triple 33 35 98⟩,
    ⟨9,triple 87 105 129⟩,
    ⟨11,triple 4 86 99⟩,
    ⟨12,triple 27 36 110⟩,
    ⟨14,triple 18 37 106⟩,
    ⟨15,triple 45 120 147⟩,
    ⟨16,triple 39 41 82⟩,
    ⟨18,triple 12 77 94⟩,
    ⟨19,triple 6 79 95⟩,
    ⟨20,triple 22 48 85⟩,
    ⟨22,triple 19 47 91⟩,
    ⟨24,triple 80 107 122⟩,
    ⟨25,triple 72 113 130⟩,
    ⟨26,triple 11 76 100⟩,
    ⟨27,triple 5 78 101⟩,
    ⟨28,triple 28 43 104⟩,
    ⟨30,triple 15 44 111⟩,
    ⟨31,triple 46 114 148⟩,
    ⟨32,triple 49 51 74⟩,
    ⟨33,triple 56 126 133⟩,
    ⟨35,triple 65 123 140⟩,
    ⟨36,triple 20 62 75⟩,
    ⟨37,triple 53 125 138⟩,
    ⟨38,triple 52 131 142⟩,
    ⟨39,triple 59 124 143⟩,
    ⟨41,triple 68 118 137⟩,
    ⟨43,triple 66 117 144⟩,
    ⟨47,triple 54 119 146⟩,
    ⟨48,triple 38 55 83⟩,
    ⟨50,triple 16 70 90⟩,
    ⟨52,triple 21 57 84⟩,
    ⟨54,triple 17 61 96⟩,
    ⟨57,triple 71 112 134⟩,
    ⟨58,triple 13 67 102⟩,
    ⟨59,triple 69 109 145⟩,
    ⟨62,triple 14 60 103⟩,
    ⟨63,triple 3 58 108⟩
  ]⟩
theorem w3_ok : Real (supp w3) := template_ok _ (by decide +kernel)

def w4 : Template := ⟨(fun i => match i.val with
  | 0 => triple 15 93 129
  | 1 => triple 22 86 144
  | 2 => triple 31 72 139
  | 3 => triple 37 102 125
  | 4 => triple 44 84 120
  | _ => triple 52 78 134
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 14 16 94⟩,
    ⟨2,triple 21 23 87⟩,
    ⟨3,triple 13 24 113⟩,
    ⟨4,triple 30 32 73⟩,
    ⟨6,triple 33 138 147⟩,
    ⟨7,triple 10 34 124⟩,
    ⟨8,triple 36 38 103⟩,
    ⟨9,triple 92 115 130⟩,
    ⟨12,triple 26 39 116⟩,
    ⟨14,triple 20 40 110⟩,
    ⟨15,triple 11 41 118⟩,
    ⟨16,triple 43 45 85⟩,
    ⟨17,triple 83 101 131⟩,
    ⟨18,triple 5 81 89⟩,
    ⟨19,triple 82 95 148⟩,
    ⟨20,triple 29 50 91⟩,
    ⟨24,triple 35 46 104⟩,
    ⟨25,triple 70 112 132⟩,
    ⟨28,triple 27 47 106⟩,
    ⟨30,triple 18 48 109⟩,
    ⟨31,triple 7 49 117⟩,
    ⟨32,triple 51 53 79⟩,
    ⟨33,triple 66 128 135⟩,
    ⟨36,triple 12 71 80⟩,
    ⟨37,triple 65 126 140⟩,
    ⟨38,triple 54 133 145⟩,
    ⟨39,triple 55 127 146⟩,
    ⟨41,triple 67 122 136⟩,
    ⟨45,triple 60 123 141⟩,
    ⟨47,triple 4 56 121⟩,
    ⟨48,triple 42 64 88⟩,
    ⟨49,triple 77 100 142⟩,
    ⟨50,triple 8 76 90⟩,
    ⟨51,triple 6 74 96⟩,
    ⟨52,triple 28 58 97⟩,
    ⟨54,triple 19 61 98⟩,
    ⟨55,triple 9 68 99⟩,
    ⟨57,triple 69 111 137⟩,
    ⟨59,triple 75 107 149⟩,
    ⟨60,triple 25 57 105⟩,
    ⟨61,triple 62 119 143⟩,
    ⟨62,triple 17 59 108⟩,
    ⟨63,triple 3 63 114⟩
  ]⟩
theorem w4_ok : Real (supp w4) := template_ok _ (by decide +kernel)

def w5 : Template := ⟨(fun i => match i.val with
  | 0 => triple 5 87 123
  | 1 => triple 18 82 136
  | 2 => triple 24 59 132
  | 3 => triple 30 94 118
  | 4 => triple 39 78 106
  | _ => triple 43 69 127
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 4 6 88⟩,
    ⟨2,triple 17 19 83⟩,
    ⟨3,triple 81 89 144⟩,
    ⟨4,triple 23 25 60⟩,
    ⟨6,triple 7 32 131⟩,
    ⟨7,triple 35 122 148⟩,
    ⟨8,triple 29 31 95⟩,
    ⟨9,triple 86 108 128⟩,
    ⟨11,triple 71 109 138⟩,
    ⟨12,triple 21 33 113⟩,
    ⟨14,triple 13 34 114⟩,
    ⟨15,triple 36 117 149⟩,
    ⟨16,triple 38 40 79⟩,
    ⟨17,triple 77 93 135⟩,
    ⟨18,triple 11 74 84⟩,
    ⟨19,triple 76 91 145⟩,
    ⟨24,triple 28 41 98⟩,
    ⟨25,triple 75 105 134⟩,
    ⟨26,triple 8 72 96⟩,
    ⟨27,triple 73 104 141⟩,
    ⟨32,triple 42 44 70⟩,
    ⟨33,triple 65 121 129⟩,
    ⟨34,triple 61 124 137⟩,
    ⟨35,triple 62 119 139⟩,
    ⟨36,triple 55 126 133⟩,
    ⟨38,triple 54 125 140⟩,
    ⟨39,triple 56 120 142⟩,
    ⟨40,triple 26 45 107⟩,
    ⟨41,triple 67 115 130⟩,
    ⟨43,triple 63 111 143⟩,
    ⟨44,triple 20 46 110⟩,
    ⟨46,triple 9 48 112⟩,
    ⟨47,triple 51 116 146⟩,
    ⟨48,triple 37 49 85⟩,
    ⟨50,triple 12 66 90⟩,
    ⟨52,triple 16 58 80⟩,
    ⟨54,triple 14 57 92⟩,
    ⟨56,triple 27 47 103⟩,
    ⟨58,triple 10 64 97⟩,
    ⟨59,triple 68 100 147⟩,
    ⟨60,triple 22 50 99⟩,
    ⟨62,triple 15 52 101⟩,
    ⟨63,triple 3 53 102⟩
  ]⟩
theorem w5_ok : Real (supp w5) := template_ok _ (by decide +kernel)

def w6 : Template := ⟨(fun i => match i.val with
  | 0 => triple 9 89 125
  | 1 => triple 18 82 137
  | 2 => triple 26 66 133
  | 3 => triple 32 95 120
  | 4 => triple 40 79 115
  | _ => triple 47 72 128
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 8 10 90⟩,
    ⟨2,triple 17 19 83⟩,
    ⟨3,triple 20 119 149⟩,
    ⟨4,triple 25 27 67⟩,
    ⟨6,triple 28 132 143⟩,
    ⟨7,triple 35 124 146⟩,
    ⟨8,triple 31 33 96⟩,
    ⟨9,triple 88 102 138⟩,
    ⟨11,triple 81 97 139⟩,
    ⟨12,triple 23 34 107⟩,
    ⟨14,triple 14 36 109⟩,
    ⟨15,triple 7 37 111⟩,
    ⟨16,triple 39 41 80⟩,
    ⟨18,triple 77 86 147⟩,
    ⟨19,triple 76 91 144⟩,
    ⟨24,triple 30 42 104⟩,
    ⟨25,triple 78 110 126⟩,
    ⟨27,triple 75 98 141⟩,
    ⟨28,triple 22 43 106⟩,
    ⟨30,triple 11 44 108⟩,
    ⟨31,triple 45 112 148⟩,
    ⟨32,triple 46 48 73⟩,
    ⟨33,triple 64 122 129⟩,
    ⟨36,triple 16 62 74⟩,
    ⟨37,triple 54 123 134⟩,
    ⟨38,triple 50 127 140⟩,
    ⟨39,triple 52 121 142⟩,
    ⟨41,triple 69 116 130⟩,
    ⟨45,triple 58 118 135⟩,
    ⟨47,triple 55 117 145⟩,
    ⟨48,triple 38 53 84⟩,
    ⟨50,triple 12 70 85⟩,
    ⟨51,triple 5 71 92⟩,
    ⟨52,triple 24 56 93⟩,
    ⟨54,triple 15 59 87⟩,
    ⟨55,triple 6 65 94⟩,
    ⟨56,triple 29 49 103⟩,
    ⟨57,triple 61 114 131⟩,
    ⟨59,triple 4 68 99⟩,
    ⟨60,triple 21 51 105⟩,
    ⟨61,triple 60 113 136⟩,
    ⟨62,triple 13 57 100⟩,
    ⟨63,triple 3 63 101⟩
  ]⟩
theorem w6_ok : Real (supp w6) := template_ok _ (by decide +kernel)

def w7 : Template := ⟨(fun i => match i.val with
  | 0 => triple 9 89 125
  | 1 => triple 17 84 141
  | 2 => triple 26 67 134
  | 3 => triple 32 97 118
  | 4 => triple 36 78 109
  | _ => triple 45 72 127
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 8 10 90⟩,
    ⟨2,triple 16 18 85⟩,
    ⟨3,triple 19 123 148⟩,
    ⟨4,triple 25 27 68⟩,
    ⟨5,triple 29 124 139⟩,
    ⟨6,triple 28 133 143⟩,
    ⟨7,triple 30 117 149⟩,
    ⟨8,triple 31 33 98⟩,
    ⟨9,triple 83 104 128⟩,
    ⟨12,triple 20 38 110⟩,
    ⟨14,triple 12 39 112⟩,
    ⟨15,triple 5 40 114⟩,
    ⟨16,triple 35 37 79⟩,
    ⟨17,triple 77 92 137⟩,
    ⟨18,triple 6 75 86⟩,
    ⟨19,triple 76 91 144⟩,
    ⟨20,triple 24 43 82⟩,
    ⟨24,triple 71 107 119⟩,
    ⟨25,triple 63 108 126⟩,
    ⟨28,triple 22 41 100⟩,
    ⟨30,triple 14 42 105⟩,
    ⟨32,triple 44 46 73⟩,
    ⟨33,triple 51 122 129⟩,
    ⟨36,triple 7 65 74⟩,
    ⟨37,triple 50 121 135⟩,
    ⟨39,triple 53 120 142⟩,
    ⟨41,triple 57 116 130⟩,
    ⟨45,triple 56 115 136⟩,
    ⟨46,triple 11 47 111⟩,
    ⟨47,triple 4 49 113⟩,
    ⟨48,triple 34 54 80⟩,
    ⟨49,triple 66 96 132⟩,
    ⟨50,triple 70 88 146⟩,
    ⟨51,triple 69 93 145⟩,
    ⟨52,triple 23 58 81⟩,
    ⟨53,triple 64 95 140⟩,
    ⟨54,triple 15 59 87⟩,
    ⟨55,triple 60 94 147⟩,
    ⟨57,triple 61 106 131⟩,
    ⟨60,triple 21 48 103⟩,
    ⟨61,triple 62 101 138⟩,
    ⟨62,triple 13 55 99⟩,
    ⟨63,triple 3 52 102⟩
  ]⟩
theorem w7_ok : Real (supp w7) := template_ok _ (by decide +kernel)

def w8 : Template := ⟨(fun i => match i.val with
  | 0 => triple 8 93 128
  | 1 => triple 22 88 143
  | 2 => triple 29 65 134
  | 3 => triple 34 97 123
  | 4 => triple 43 81 117
  | _ => triple 54 73 132
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 7 9 94⟩,
    ⟨2,triple 21 23 89⟩,
    ⟨3,triple 6 24 122⟩,
    ⟨4,triple 28 30 66⟩,
    ⟨5,triple 39 127 140⟩,
    ⟨6,triple 31 131 147⟩,
    ⟨7,triple 5 37 126⟩,
    ⟨8,triple 33 35 98⟩,
    ⟨9,triple 87 108 129⟩,
    ⟨11,triple 86 105 144⟩,
    ⟨12,triple 25 36 118⟩,
    ⟨13,triple 48 121 141⟩,
    ⟨14,triple 16 38 111⟩,
    ⟨15,triple 40 115 149⟩,
    ⟨16,triple 42 44 82⟩,
    ⟨18,triple 12 78 90⟩,
    ⟨19,triple 79 95 146⟩,
    ⟨20,triple 20 52 85⟩,
    ⟨22,triple 19 50 92⟩,
    ⟨24,triple 32 45 106⟩,
    ⟨25,triple 80 112 130⟩,
    ⟨26,triple 10 76 99⟩,
    ⟨27,triple 4 77 100⟩,
    ⟨28,triple 26 46 102⟩,
    ⟨29,triple 51 116 142⟩,
    ⟨30,triple 13 47 109⟩,
    ⟨31,triple 49 114 148⟩,
    ⟨32,triple 53 55 74⟩,
    ⟨33,triple 68 124 133⟩,
    ⟨36,triple 27 63 75⟩,
    ⟨37,triple 61 125 135⟩,
    ⟨41,triple 69 119 136⟩,
    ⟨45,triple 58 120 138⟩,
    ⟨48,triple 41 56 83⟩,
    ⟨50,triple 14 71 91⟩,
    ⟨52,triple 18 64 84⟩,
    ⟨54,triple 17 59 96⟩,
    ⟨57,triple 72 110 137⟩,
    ⟨58,triple 11 67 101⟩,
    ⟨59,triple 70 107 145⟩,
    ⟨61,triple 62 113 139⟩,
    ⟨62,triple 15 57 103⟩,
    ⟨63,triple 3 60 104⟩
  ]⟩
theorem w8_ok : Real (supp w8) := template_ok _ (by decide +kernel)

def w9 : Template := ⟨(fun i => match i.val with
  | 0 => triple 8 82 124
  | 1 => triple 17 79 142
  | 2 => triple 25 63 134
  | 3 => triple 32 94 118
  | 4 => triple 39 77 111
  | _ => triple 46 71 130
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 7 9 83⟩,
    ⟨2,triple 16 18 80⟩,
    ⟨3,triple 19 117 149⟩,
    ⟨4,triple 24 26 64⟩,
    ⟨5,triple 29 123 141⟩,
    ⟨6,triple 27 129 146⟩,
    ⟨7,triple 28 122 147⟩,
    ⟨8,triple 31 33 95⟩,
    ⟨9,triple 81 102 125⟩,
    ⟨12,triple 20 34 112⟩,
    ⟨13,triple 43 116 139⟩,
    ⟨14,triple 14 35 105⟩,
    ⟨15,triple 5 36 107⟩,
    ⟨16,triple 38 40 78⟩,
    ⟨17,triple 76 93 127⟩,
    ⟨18,triple 10 73 85⟩,
    ⟨19,triple 74 88 145⟩,
    ⟨24,triple 75 108 119⟩,
    ⟨25,triple 69 109 126⟩,
    ⟨28,triple 21 41 103⟩,
    ⟨30,triple 15 42 99⟩,
    ⟨31,triple 6 44 100⟩,
    ⟨32,triple 45 47 72⟩,
    ⟨33,triple 65 120 131⟩,
    ⟨36,triple 54 128 135⟩,
    ⟨37,triple 49 121 136⟩,
    ⟨41,triple 59 115 132⟩,
    ⟨45,triple 57 114 137⟩,
    ⟨47,triple 55 113 143⟩,
    ⟨48,triple 37 52 84⟩,
    ⟨49,triple 70 91 140⟩,
    ⟨50,triple 11 66 86⟩,
    ⟨51,triple 4 68 89⟩,
    ⟨52,triple 22 56 87⟩,
    ⟨54,triple 12 58 90⟩,
    ⟨55,triple 61 92 148⟩,
    ⟨56,triple 30 53 96⟩,
    ⟨57,triple 62 110 133⟩,
    ⟨59,triple 67 104 144⟩,
    ⟨60,triple 23 48 97⟩,
    ⟨61,triple 60 106 138⟩,
    ⟨62,triple 13 50 98⟩,
    ⟨63,triple 3 51 101⟩
  ]⟩
theorem w9_ok : Real (supp w9) := template_ok _ (by decide +kernel)

def w10 : Template := ⟨(fun i => match i.val with
  | 0 => triple 6 89 125
  | 1 => triple 18 82 142
  | 2 => triple 27 64 131
  | 3 => triple 34 92 121
  | 4 => triple 42 77 115
  | _ => triple 51 71 128
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 5 7 90⟩,
    ⟨2,triple 17 19 83⟩,
    ⟨3,triple 20 114 149⟩,
    ⟨4,triple 26 28 65⟩,
    ⟨5,triple 31 120 140⟩,
    ⟨6,triple 29 127 146⟩,
    ⟨7,triple 30 124 147⟩,
    ⟨8,triple 33 35 93⟩,
    ⟨9,triple 80 116 132⟩,
    ⟨10,triple 8 79 94⟩,
    ⟨11,triple 81 96 143⟩,
    ⟨12,triple 23 36 108⟩,
    ⟨13,triple 39 113 141⟩,
    ⟨14,triple 14 37 110⟩,
    ⟨15,triple 38 119 148⟩,
    ⟨16,triple 41 43 78⟩,
    ⟨18,triple 11 75 85⟩,
    ⟨20,triple 25 47 88⟩,
    ⟨24,triple 32 44 103⟩,
    ⟨25,triple 76 105 133⟩,
    ⟨26,triple 9 73 95⟩,
    ⟨27,triple 74 104 144⟩,
    ⟨28,triple 22 45 106⟩,
    ⟨29,triple 49 112 139⟩,
    ⟨30,triple 15 46 100⟩,
    ⟨31,triple 4 48 101⟩,
    ⟨32,triple 50 52 72⟩,
    ⟨33,triple 55 123 129⟩,
    ⟨36,triple 53 126 134⟩,
    ⟨37,triple 54 122 135⟩,
    ⟨41,triple 61 118 130⟩,
    ⟨45,triple 59 117 136⟩,
    ⟨48,triple 40 66 84⟩,
    ⟨50,triple 12 68 91⟩,
    ⟨52,triple 24 60 86⟩,
    ⟨54,triple 16 62 87⟩,
    ⟨57,triple 70 109 137⟩,
    ⟨58,triple 10 67 97⟩,
    ⟨59,triple 69 107 145⟩,
    ⟨60,triple 21 57 98⟩,
    ⟨61,triple 63 111 138⟩,
    ⟨62,triple 13 58 99⟩,
    ⟨63,triple 3 56 102⟩
  ]⟩
theorem w10_ok : Real (supp w10) := template_ok _ (by decide +kernel)

def w11 : Template := ⟨(fun i => match i.val with
  | 0 => triple 11 90 127
  | 1 => triple 19 85 140
  | 2 => triple 28 68 136
  | 3 => triple 35 97 123
  | 4 => triple 41 81 118
  | _ => triple 48 75 131
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 10 12 91⟩,
    ⟨2,triple 18 20 86⟩,
    ⟨3,triple 21 117 149⟩,
    ⟨4,triple 27 29 69⟩,
    ⟨6,triple 50 135 141⟩,
    ⟨7,triple 30 116 148⟩,
    ⟨8,triple 34 36 98⟩,
    ⟨9,triple 89 119 128⟩,
    ⟨11,triple 84 99 143⟩,
    ⟨12,triple 23 37 113⟩,
    ⟨14,triple 17 38 107⟩,
    ⟨15,triple 39 115 147⟩,
    ⟨16,triple 40 42 82⟩,
    ⟨18,triple 80 88 146⟩,
    ⟨19,triple 5 79 92⟩,
    ⟨24,triple 32 43 103⟩,
    ⟨25,triple 74 109 129⟩,
    ⟨27,triple 4 78 100⟩,
    ⟨28,triple 24 44 105⟩,
    ⟨30,triple 16 45 106⟩,
    ⟨31,triple 8 46 114⟩,
    ⟨32,triple 47 49 76⟩,
    ⟨33,triple 70 124 132⟩,
    ⟨36,triple 26 57 77⟩,
    ⟨37,triple 61 125 137⟩,
    ⟨38,triple 59 130 142⟩,
    ⟨39,triple 52 126 144⟩,
    ⟨41,triple 64 122 133⟩,
    ⟨45,triple 62 120 138⟩,
    ⟨47,triple 54 121 145⟩,
    ⟨48,triple 33 55 87⟩,
    ⟨50,triple 13 71 93⟩,
    ⟨51,triple 7 73 94⟩,
    ⟨52,triple 25 56 83⟩,
    ⟨54,triple 15 63 95⟩,
    ⟨55,triple 9 65 96⟩,
    ⟨56,triple 31 51 101⟩,
    ⟨57,triple 67 110 134⟩,
    ⟨59,triple 6 72 104⟩,
    ⟨60,triple 22 60 102⟩,
    ⟨61,triple 66 108 139⟩,
    ⟨62,triple 14 53 112⟩,
    ⟨63,triple 3 58 111⟩
  ]⟩
theorem w11_ok : Real (supp w11) := template_ok _ (by decide +kernel)

def w12 : Template := ⟨(fun i => match i.val with
  | 0 => triple 10 90 127
  | 1 => triple 22 86 142
  | 2 => triple 28 63 136
  | 3 => triple 35 98 122
  | 4 => triple 41 81 113
  | _ => triple 48 74 133
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 9 11 91⟩,
    ⟨2,triple 21 23 87⟩,
    ⟨3,triple 4 85 92⟩,
    ⟨4,triple 27 29 64⟩,
    ⟨6,triple 44 132 146⟩,
    ⟨7,triple 30 126 148⟩,
    ⟨8,triple 34 36 99⟩,
    ⟨9,triple 89 114 128⟩,
    ⟨12,triple 26 37 110⟩,
    ⟨14,triple 15 38 119⟩,
    ⟨15,triple 39 121 149⟩,
    ⟨16,triple 40 42 82⟩,
    ⟨17,triple 80 97 129⟩,
    ⟨18,triple 12 76 93⟩,
    ⟨19,triple 6 78 94⟩,
    ⟨24,triple 31 43 107⟩,
    ⟨25,triple 79 104 140⟩,
    ⟨27,triple 5 77 100⟩,
    ⟨28,triple 24 45 108⟩,
    ⟨30,triple 16 46 111⟩,
    ⟨32,triple 47 49 75⟩,
    ⟨33,triple 67 124 134⟩,
    ⟨36,triple 58 131 137⟩,
    ⟨37,triple 60 125 138⟩,
    ⟨38,triple 57 130 143⟩,
    ⟨39,triple 59 123 144⟩,
    ⟨41,triple 68 117 139⟩,
    ⟨43,triple 65 115 145⟩,
    ⟨45,triple 61 120 141⟩,
    ⟨46,triple 13 50 116⟩,
    ⟨47,triple 7 52 118⟩,
    ⟨48,triple 33 69 83⟩,
    ⟨50,triple 17 71 88⟩,
    ⟨51,triple 8 72 95⟩,
    ⟨52,triple 20 55 84⟩,
    ⟨54,triple 18 62 96⟩,
    ⟨56,triple 32 51 101⟩,
    ⟨57,triple 73 112 135⟩,
    ⟨58,triple 14 66 102⟩,
    ⟨59,triple 70 109 147⟩,
    ⟨60,triple 25 53 103⟩,
    ⟨62,triple 19 54 105⟩,
    ⟨63,triple 3 56 106⟩
  ]⟩
theorem w12_ok : Real (supp w12) := template_ok _ (by decide +kernel)

def w13 : Template := ⟨(fun i => match i.val with
  | 0 => triple 7 86 123
  | 1 => triple 19 81 136
  | 2 => triple 26 59 130
  | 3 => triple 31 92 117
  | 4 => triple 37 76 111
  | _ => triple 45 68 126
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 6 8 87⟩,
    ⟨2,triple 18 20 82⟩,
    ⟨3,triple 21 110 149⟩,
    ⟨4,triple 25 27 60⟩,
    ⟨6,triple 47 129 137⟩,
    ⟨7,triple 28 116 148⟩,
    ⟨8,triple 30 32 93⟩,
    ⟨9,triple 80 97 131⟩,
    ⟨11,triple 79 95 139⟩,
    ⟨12,triple 22 33 104⟩,
    ⟨14,triple 14 34 108⟩,
    ⟨15,triple 35 115 147⟩,
    ⟨16,triple 36 38 77⟩,
    ⟨18,triple 74 84 146⟩,
    ⟨19,triple 72 89 144⟩,
    ⟨20,triple 24 41 90⟩,
    ⟨22,triple 16 42 91⟩,
    ⟨24,triple 75 109 118⟩,
    ⟨25,triple 73 105 127⟩,
    ⟨26,triple 9 70 94⟩,
    ⟨27,triple 71 98 142⟩,
    ⟨28,triple 23 39 101⟩,
    ⟨30,triple 12 40 106⟩,
    ⟨31,triple 5 43 102⟩,
    ⟨32,triple 44 46 69⟩,
    ⟨33,triple 56 122 128⟩,
    ⟨35,triple 61 119 138⟩,
    ⟨36,triple 49 125 132⟩,
    ⟨37,triple 54 120 133⟩,
    ⟨38,triple 48 124 140⟩,
    ⟨39,triple 50 121 143⟩,
    ⟨41,triple 64 113 134⟩,
    ⟨43,triple 62 112 141⟩,
    ⟨47,triple 52 114 145⟩,
    ⟨48,triple 29 51 88⟩,
    ⟨50,triple 13 66 83⟩,
    ⟨52,triple 17 58 78⟩,
    ⟨54,triple 15 57 85⟩,
    ⟨57,triple 67 107 135⟩,
    ⟨58,triple 10 63 96⟩,
    ⟨59,triple 4 65 99⟩,
    ⟨62,triple 11 55 100⟩,
    ⟨63,triple 3 53 103⟩
  ]⟩
theorem w13_ok : Real (supp w13) := template_ok _ (by decide +kernel)

def w14 : Template := ⟨(fun i => match i.val with
  | 0 => triple 11 87 126
  | 1 => triple 19 83 141
  | 2 => triple 28 67 135
  | 3 => triple 35 94 119
  | 4 => triple 41 78 112
  | _ => triple 47 73 129
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 10 12 88⟩,
    ⟨2,triple 18 20 84⟩,
    ⟨3,triple 8 21 124⟩,
    ⟨4,triple 27 29 68⟩,
    ⟨5,triple 32 125 140⟩,
    ⟨6,triple 4 30 134⟩,
    ⟨7,triple 9 31 118⟩,
    ⟨8,triple 34 36 95⟩,
    ⟨9,triple 82 98 130⟩,
    ⟨11,triple 81 102 142⟩,
    ⟨12,triple 24 37 113⟩,
    ⟨14,triple 15 38 114⟩,
    ⟨15,triple 39 109 149⟩,
    ⟨16,triple 40 42 79⟩,
    ⟨18,triple 13 75 85⟩,
    ⟨19,triple 5 76 90⟩,
    ⟨24,triple 66 111 120⟩,
    ⟨25,triple 65 110 127⟩,
    ⟨27,triple 77 97 143⟩,
    ⟨28,triple 25 43 99⟩,
    ⟨30,triple 16 44 105⟩,
    ⟨31,triple 45 106 147⟩,
    ⟨32,triple 46 48 74⟩,
    ⟨33,triple 55 123 131⟩,
    ⟨36,triple 51 128 136⟩,
    ⟨37,triple 59 121 137⟩,
    ⟨39,triple 52 122 144⟩,
    ⟨41,triple 61 117 132⟩,
    ⟨45,triple 60 115 138⟩,
    ⟨47,triple 54 116 145⟩,
    ⟨48,triple 22 69 89⟩,
    ⟨50,triple 7 72 86⟩,
    ⟨51,triple 6 70 91⟩,
    ⟨52,triple 26 62 80⟩,
    ⟨54,triple 17 56 92⟩,
    ⟨55,triple 63 93 148⟩,
    ⟨56,triple 33 49 96⟩,
    ⟨57,triple 64 107 133⟩,
    ⟨59,triple 71 100 146⟩,
    ⟨60,triple 23 50 103⟩,
    ⟨61,triple 57 108 139⟩,
    ⟨62,triple 14 53 104⟩,
    ⟨63,triple 3 58 101⟩
  ]⟩
theorem w14_ok : Real (supp w14) := template_ok _ (by decide +kernel)

def w15 : Template := ⟨(fun i => match i.val with
  | 0 => triple 10 86 122
  | 1 => triple 18 81 133
  | 2 => triple 24 56 131
  | 3 => triple 29 95 117
  | 4 => triple 35 75 109
  | _ => triple 44 68 128
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 9 11 87⟩,
    ⟨2,triple 17 19 82⟩,
    ⟨3,triple 79 89 139⟩,
    ⟨4,triple 23 25 57⟩,
    ⟨6,triple 32 127 141⟩,
    ⟨7,triple 7 26 116⟩,
    ⟨8,triple 28 30 96⟩,
    ⟨9,triple 80 101 123⟩,
    ⟨11,triple 78 104 135⟩,
    ⟨12,triple 20 31 111⟩,
    ⟨14,triple 13 33 112⟩,
    ⟨15,triple 5 37 113⟩,
    ⟨16,triple 34 36 76⟩,
    ⟨18,triple 73 83 145⟩,
    ⟨19,triple 72 90 142⟩,
    ⟨20,triple 22 40 91⟩,
    ⟨22,triple 15 41 94⟩,
    ⟨24,triple 74 107 118⟩,
    ⟨25,triple 66 108 124⟩,
    ⟨27,triple 71 97 140⟩,
    ⟨28,triple 21 38 99⟩,
    ⟨30,triple 14 39 105⟩,
    ⟨31,triple 8 42 102⟩,
    ⟨32,triple 43 45 69⟩,
    ⟨33,triple 61 121 129⟩,
    ⟨34,triple 58 125 134⟩,
    ⟨35,triple 59 119 136⟩,
    ⟨36,triple 55 70 149⟩,
    ⟨38,triple 49 126 137⟩,
    ⟨39,triple 4 46 120⟩,
    ⟨41,triple 62 114 130⟩,
    ⟨43,triple 60 110 138⟩,
    ⟨47,triple 47 115 143⟩,
    ⟨48,triple 27 50 88⟩,
    ⟨50,triple 67 84 147⟩,
    ⟨51,triple 65 92 146⟩,
    ⟨52,triple 16 53 77⟩,
    ⟨54,triple 54 85 148⟩,
    ⟨55,triple 6 52 93⟩,
    ⟨57,triple 63 106 132⟩,
    ⟨59,triple 64 100 144⟩,
    ⟨62,triple 12 51 98⟩,
    ⟨63,triple 3 48 103⟩
  ]⟩
theorem w15_ok : Real (supp w15) := template_ok _ (by decide +kernel)

def w16 : Template := ⟨(fun i => match i.val with
  | 0 => triple 8 83 120
  | 1 => triple 14 77 135
  | 2 => triple 22 58 128
  | 3 => triple 27 89 114
  | 4 => triple 33 73 108
  | _ => triple 40 68 124
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 7 9 84⟩,
    ⟨2,triple 13 15 78⟩,
    ⟨3,triple 16 107 149⟩,
    ⟨4,triple 21 23 59⟩,
    ⟨6,triple 42 127 136⟩,
    ⟨7,triple 35 118 142⟩,
    ⟨8,triple 26 28 90⟩,
    ⟨9,triple 76 93 129⟩,
    ⟨11,triple 75 91 137⟩,
    ⟨12,triple 17 29 109⟩,
    ⟨14,triple 12 30 100⟩,
    ⟨15,triple 31 113 146⟩,
    ⟨16,triple 32 34 74⟩,
    ⟨18,triple 72 80 144⟩,
    ⟨19,triple 71 86 143⟩,
    ⟨24,triple 67 106 115⟩,
    ⟨25,triple 65 104 121⟩,
    ⟨27,triple 70 94 139⟩,
    ⟨28,triple 20 36 97⟩,
    ⟨30,triple 11 37 99⟩,
    ⟨31,triple 38 105 147⟩,
    ⟨32,triple 39 41 69⟩,
    ⟨33,triple 54 119 125⟩,
    ⟨36,triple 45 123 130⟩,
    ⟨37,triple 51 116 131⟩,
    ⟨38,triple 43 122 138⟩,
    ⟨39,triple 46 117 140⟩,
    ⟨41,triple 61 110 132⟩,
    ⟨45,triple 49 112 133⟩,
    ⟨47,triple 52 111 141⟩,
    ⟨48,triple 24 60 79⟩,
    ⟨50,triple 66 81 148⟩,
    ⟨51,triple 63 87 145⟩,
    ⟨52,triple 18 53 85⟩,
    ⟨54,triple 6 56 82⟩,
    ⟨55,triple 5 55 88⟩,
    ⟨56,triple 25 44 92⟩,
    ⟨57,triple 64 103 126⟩,
    ⟨59,triple 4 62 95⟩,
    ⟨60,triple 19 47 96⟩,
    ⟨61,triple 57 101 134⟩,
    ⟨62,triple 10 48 98⟩,
    ⟨63,triple 3 50 102⟩
  ]⟩
theorem w16_ok : Real (supp w16) := template_ok _ (by decide +kernel)

def w17 : Template := ⟨(fun i => match i.val with
  | 0 => triple 5 88 126
  | 1 => triple 17 86 139
  | 2 => triple 26 63 135
  | 3 => triple 30 97 120
  | 4 => triple 39 79 113
  | _ => triple 47 72 129
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 4 6 89⟩,
    ⟨2,triple 16 18 87⟩,
    ⟨3,triple 84 91 141⟩,
    ⟨4,triple 25 27 64⟩,
    ⟨5,triple 36 125 138⟩,
    ⟨6,triple 7 32 128⟩,
    ⟨7,triple 34 123 147⟩,
    ⟨8,triple 29 31 98⟩,
    ⟨9,triple 85 106 130⟩,
    ⟨12,triple 20 33 109⟩,
    ⟨14,triple 13 35 110⟩,
    ⟨15,triple 43 118 148⟩,
    ⟨16,triple 38 40 80⟩,
    ⟨17,triple 78 96 133⟩,
    ⟨18,triple 8 75 90⟩,
    ⟨19,triple 77 93 146⟩,
    ⟨20,triple 23 45 83⟩,
    ⟨24,triple 28 41 105⟩,
    ⟨25,triple 71 112 127⟩,
    ⟨27,triple 76 100 142⟩,
    ⟨28,triple 21 42 102⟩,
    ⟨30,triple 14 44 103⟩,
    ⟨32,triple 46 48 73⟩,
    ⟨33,triple 55 124 131⟩,
    ⟨36,triple 24 58 74⟩,
    ⟨37,triple 53 122 136⟩,
    ⟨39,triple 50 121 143⟩,
    ⟨41,triple 57 119 134⟩,
    ⟨43,triple 65 114 140⟩,
    ⟨45,triple 61 117 137⟩,
    ⟨46,triple 9 49 115⟩,
    ⟨47,triple 60 116 144⟩,
    ⟨48,triple 37 54 81⟩,
    ⟨50,triple 11 67 92⟩,
    ⟨51,triple 69 94 149⟩,
    ⟨52,triple 22 62 82⟩,
    ⟨54,triple 15 56 95⟩,
    ⟨57,triple 70 111 132⟩,
    ⟨58,triple 10 66 99⟩,
    ⟨59,triple 68 107 145⟩,
    ⟨60,triple 19 51 101⟩,
    ⟨62,triple 12 52 108⟩,
    ⟨63,triple 3 59 104⟩
  ]⟩
theorem w17_ok : Real (supp w17) := template_ok _ (by decide +kernel)

def w18 : Template := ⟨(fun i => match i.val with
  | 0 => triple 13 93 132
  | 1 => triple 23 87 145
  | 2 => triple 32 66 138
  | 3 => triple 38 100 124
  | 4 => triple 44 84 117
  | _ => triple 50 76 135
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 12 14 94⟩,
    ⟨2,triple 22 24 88⟩,
    ⟨3,triple 25 131 149⟩,
    ⟨4,triple 31 33 67⟩,
    ⟨5,triple 47 129 142⟩,
    ⟨6,triple 21 34 115⟩,
    ⟨7,triple 35 130 148⟩,
    ⟨8,triple 37 39 101⟩,
    ⟨9,triple 92 106 133⟩,
    ⟨12,triple 28 41 108⟩,
    ⟨14,triple 16 40 121⟩,
    ⟨15,triple 9 42 122⟩,
    ⟨16,triple 43 45 85⟩,
    ⟨17,triple 82 98 137⟩,
    ⟨18,triple 81 89 147⟩,
    ⟨19,triple 5 79 95⟩,
    ⟨24,triple 83 110 125⟩,
    ⟨25,triple 75 111 134⟩,
    ⟨27,triple 80 103 146⟩,
    ⟨28,triple 26 46 113⟩,
    ⟨30,triple 19 48 109⟩,
    ⟨32,triple 49 51 77⟩,
    ⟨33,triple 68 126 139⟩,
    ⟨36,triple 30 65 78⟩,
    ⟨37,triple 63 128 140⟩,
    ⟨39,triple 4 52 127⟩,
    ⟨41,triple 69 119 141⟩,
    ⟨45,triple 58 123 143⟩,
    ⟨46,triple 15 53 118⟩,
    ⟨47,triple 6 55 120⟩,
    ⟨48,triple 20 72 86⟩,
    ⟨50,triple 10 73 90⟩,
    ⟨51,triple 8 71 96⟩,
    ⟨52,triple 29 59 91⟩,
    ⟨54,triple 17 64 97⟩,
    ⟨55,triple 11 60 99⟩,
    ⟨56,triple 36 54 102⟩,
    ⟨57,triple 74 114 136⟩,
    ⟨59,triple 7 70 104⟩,
    ⟨60,triple 27 56 105⟩,
    ⟨61,triple 61 116 144⟩,
    ⟨62,triple 18 57 107⟩,
    ⟨63,triple 3 62 112⟩
  ]⟩
theorem w18_ok : Real (supp w18) := template_ok _ (by decide +kernel)

def w19 : Template := ⟨(fun i => match i.val with
  | 0 => triple 14 90 128
  | 1 => triple 21 84 145
  | 2 => triple 28 64 135
  | 3 => triple 35 97 123
  | 4 => triple 43 80 119
  | _ => triple 50 72 131
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 13 15 91⟩,
    ⟨2,triple 20 22 85⟩,
    ⟨3,triple 83 92 147⟩,
    ⟨4,triple 27 29 65⟩,
    ⟨5,triple 38 127 141⟩,
    ⟨6,triple 6 30 130⟩,
    ⟨7,triple 12 31 109⟩,
    ⟨8,triple 34 36 98⟩,
    ⟨9,triple 75 120 132⟩,
    ⟨11,triple 82 111 146⟩,
    ⟨12,triple 26 37 105⟩,
    ⟨13,triple 41 118 144⟩,
    ⟨14,triple 19 39 107⟩,
    ⟨15,triple 11 40 108⟩,
    ⟨16,triple 42 44 81⟩,
    ⟨18,triple 78 87 149⟩,
    ⟨19,triple 77 94 148⟩,
    ⟨24,triple 79 115 124⟩,
    ⟨25,triple 76 112 136⟩,
    ⟨27,triple 4 74 99⟩,
    ⟨28,triple 25 45 103⟩,
    ⟨29,triple 48 117 143⟩,
    ⟨30,triple 17 46 106⟩,
    ⟨31,triple 8 47 114⟩,
    ⟨32,triple 49 51 73⟩,
    ⟨33,triple 67 125 133⟩,
    ⟨36,triple 53 129 137⟩,
    ⟨37,triple 60 126 138⟩,
    ⟨41,triple 62 121 134⟩,
    ⟨45,triple 56 122 140⟩,
    ⟨48,triple 32 66 86⟩,
    ⟨50,triple 9 71 88⟩,
    ⟨51,triple 7 69 95⟩,
    ⟨52,triple 23 61 93⟩,
    ⟨54,triple 18 63 89⟩,
    ⟨55,triple 10 57 96⟩,
    ⟨56,triple 33 52 100⟩,
    ⟨57,triple 70 113 139⟩,
    ⟨59,triple 5 68 101⟩,
    ⟨60,triple 24 54 102⟩,
    ⟨61,triple 58 116 142⟩,
    ⟨62,triple 16 55 104⟩,
    ⟨63,triple 3 59 110⟩
  ]⟩
theorem w19_ok : Real (supp w19) := template_ok _ (by decide +kernel)

def w20 : Template := ⟨(fun i => match i.val with
  | 0 => triple 12 90 138
  | 1 => triple 24 73 152
  | 2 => triple 30 102 128
  | 3 => triple 36 94 118
  | 4 => triple 42 84 145
  | _ => triple 54 79 134
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 11 13 91⟩,
    ⟨2,triple 23 25 74⟩,
    ⟨3,triple 5 38 137⟩,
    ⟨4,triple 29 31 103⟩,
    ⟨6,triple 20 32 111⟩,
    ⟨7,triple 8 39 123⟩,
    ⟨8,triple 35 37 95⟩,
    ⟨9,triple 88 98 140⟩,
    ⟨12,triple 89 114 129⟩,
    ⟨13,triple 87 113 139⟩,
    ⟨14,triple 17 40 115⟩,
    ⟨16,triple 41 43 85⟩,
    ⟨17,triple 50 132 147⟩,
    ⟨18,triple 44 144 153⟩,
    ⟨19,triple 47 131 155⟩,
    ⟨21,triple 52 127 151⟩,
    ⟨22,triple 15 45 120⟩,
    ⟨23,triple 6 48 122⟩,
    ⟨24,triple 33 46 105⟩,
    ⟨25,triple 83 99 148⟩,
    ⟨28,triple 27 49 107⟩,
    ⟨29,triple 4 82 104⟩,
    ⟨30,triple 18 51 109⟩,
    ⟨32,triple 53 55 80⟩,
    ⟨33,triple 60 133 141⟩,
    ⟨34,triple 22 67 81⟩,
    ⟨36,triple 76 124 135⟩,
    ⟨37,triple 71 125 142⟩,
    ⟨44,triple 72 117 136⟩,
    ⟨45,triple 77 116 143⟩,
    ⟨48,triple 28 61 92⟩,
    ⟨49,triple 69 130 146⟩,
    ⟨50,triple 21 65 86⟩,
    ⟨51,triple 10 66 93⟩,
    ⟨53,triple 62 126 149⟩,
    ⟨54,triple 14 56 119⟩,
    ⟨55,triple 70 121 154⟩,
    ⟨56,triple 34 57 96⟩,
    ⟨57,triple 7 75 97⟩,
    ⟨58,triple 19 63 100⟩,
    ⟨59,triple 9 64 101⟩,
    ⟨60,triple 26 58 106⟩,
    ⟨61,triple 78 110 150⟩,
    ⟨62,triple 16 59 108⟩,
    ⟨63,triple 3 68 112⟩
  ]⟩
theorem w20_ok : Real (supp w20) := template_ok _ (by decide +kernel)

def w21 : Template := ⟨(fun i => match i.val with
  | 0 => triple 18 88 153
  | 1 => triple 28 112 135
  | 2 => triple 33 102 146
  | 3 => triple 39 71 142
  | 4 => triple 47 94 125
  | _ => triple 53 81 139
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 17 19 89⟩,
    ⟨2,triple 27 29 113⟩,
    ⟨3,triple 14 30 134⟩,
    ⟨4,triple 32 34 103⟩,
    ⟨5,triple 4 55 145⟩,
    ⟨6,triple 101 114 147⟩,
    ⟨7,triple 12 35 132⟩,
    ⟨8,triple 38 40 72⟩,
    ⟨12,triple 26 44 111⟩,
    ⟨13,triple 7 41 138⟩,
    ⟨14,triple 24 43 120⟩,
    ⟨15,triple 9 42 130⟩,
    ⟨16,triple 46 48 95⟩,
    ⟨17,triple 85 98 158⟩,
    ⟨18,triple 86 117 143⟩,
    ⟨20,triple 87 107 151⟩,
    ⟨21,triple 84 104 157⟩,
    ⟨22,triple 93 116 148⟩,
    ⟨23,triple 5 83 115⟩,
    ⟨24,triple 37 49 105⟩,
    ⟨28,triple 31 50 108⟩,
    ⟨30,triple 22 51 118⟩,
    ⟨32,triple 52 54 82⟩,
    ⟨33,triple 13 79 90⟩,
    ⟨34,triple 68 133 140⟩,
    ⟨38,triple 74 128 149⟩,
    ⟨39,triple 73 126 154⟩,
    ⟨40,triple 25 69 91⟩,
    ⟨41,triple 15 70 92⟩,
    ⟨42,triple 66 131 144⟩,
    ⟨44,triple 64 137 150⟩,
    ⟨45,triple 62 136 155⟩,
    ⟨46,triple 20 56 127⟩,
    ⟨47,triple 6 57 129⟩,
    ⟨48,triple 45 63 96⟩,
    ⟨49,triple 10 77 99⟩,
    ⟨50,triple 80 121 141⟩,
    ⟨53,triple 8 76 106⟩,
    ⟨54,triple 78 119 152⟩,
    ⟨55,triple 75 123 156⟩,
    ⟨56,triple 36 65 97⟩,
    ⟨57,triple 16 60 100⟩,
    ⟨60,triple 23 59 109⟩,
    ⟨61,triple 11 67 110⟩,
    ⟨62,triple 21 58 124⟩,
    ⟨63,triple 3 61 122⟩
  ]⟩
theorem w21_ok : Real (supp w21) := template_ok _ (by decide +kernel)

def w22 : Template := ⟨(fun i => match i.val with
  | 0 => triple 19 94 142
  | 1 => triple 31 75 152
  | 2 => triple 36 108 132
  | 3 => triple 43 99 125
  | 4 => triple 49 89 147
  | _ => triple 58 83 138
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 18 20 95⟩,
    ⟨2,triple 30 32 76⟩,
    ⟨3,triple 14 38 137⟩,
    ⟨4,triple 35 37 109⟩,
    ⟨6,triple 26 39 122⟩,
    ⟨7,triple 15 45 128⟩,
    ⟨8,triple 42 44 100⟩,
    ⟨9,triple 93 103 149⟩,
    ⟨12,triple 98 115 133⟩,
    ⟨13,triple 5 92 110⟩,
    ⟨14,triple 27 46 117⟩,
    ⟨15,triple 17 47 119⟩,
    ⟨16,triple 48 50 90⟩,
    ⟨17,triple 11 88 96⟩,
    ⟨18,triple 4 60 146⟩,
    ⟨19,triple 6 61 141⟩,
    ⟨23,triple 12 51 127⟩,
    ⟨24,triple 34 53 105⟩,
    ⟨25,triple 8 86 101⟩,
    ⟨26,triple 28 55 107⟩,
    ⟨28,triple 33 52 113⟩,
    ⟨29,triple 87 121 148⟩,
    ⟨30,triple 23 54 116⟩,
    ⟨31,triple 16 56 118⟩,
    ⟨32,triple 57 59 84⟩,
    ⟨33,triple 78 135 143⟩,
    ⟨34,triple 29 74 85⟩,
    ⟨36,triple 81 129 139⟩,
    ⟨37,triple 69 131 144⟩,
    ⟨44,triple 82 123 140⟩,
    ⟨45,triple 70 124 145⟩,
    ⟨48,triple 41 72 91⟩,
    ⟨49,triple 65 136 150⟩,
    ⟨50,triple 24 73 97⟩,
    ⟨51,triple 7 62 134⟩,
    ⟨53,triple 67 130 151⟩,
    ⟨55,triple 9 63 126⟩,
    ⟨56,triple 40 64 102⟩,
    ⟨57,triple 13 80 104⟩,
    ⟨58,triple 25 68 106⟩,
    ⟨60,triple 21 77 111⟩,
    ⟨61,triple 10 79 112⟩,
    ⟨62,triple 22 66 114⟩,
    ⟨63,triple 3 71 120⟩
  ]⟩
theorem w22_ok : Real (supp w22) := template_ok _ (by decide +kernel)

def w23 : Template := ⟨(fun i => match i.val with
  | 0 => triple 10 84 129
  | 1 => triple 21 68 139
  | 2 => triple 28 93 119
  | 3 => triple 32 86 105
  | 4 => triple 38 79 134
  | _ => triple 47 72 125
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 9 11 85⟩,
    ⟨2,triple 20 22 69⟩,
    ⟨3,triple 8 23 118⟩,
    ⟨4,triple 27 29 94⟩,
    ⟨6,triple 16 34 112⟩,
    ⟨7,triple 35 115 145⟩,
    ⟨8,triple 31 33 87⟩,
    ⟨9,triple 83 90 142⟩,
    ⟨12,triple 71 100 120⟩,
    ⟨13,triple 82 96 140⟩,
    ⟨16,triple 37 39 80⟩,
    ⟨17,triple 43 128 135⟩,
    ⟨18,triple 40 133 141⟩,
    ⟨19,triple 44 122 144⟩,
    ⟨20,triple 25 41 108⟩,
    ⟨22,triple 15 42 110⟩,
    ⟨23,triple 7 45 113⟩,
    ⟨24,triple 13 76 88⟩,
    ⟨25,triple 5 78 91⟩,
    ⟨28,triple 12 75 95⟩,
    ⟨29,triple 4 77 97⟩,
    ⟨32,triple 46 48 73⟩,
    ⟨33,triple 57 124 130⟩,
    ⟨34,triple 67 74 146⟩,
    ⟨36,triple 65 116 126⟩,
    ⟨37,triple 60 117 131⟩,
    ⟨44,triple 62 104 127⟩,
    ⟨45,triple 61 103 132⟩,
    ⟨48,triple 36 49 106⟩,
    ⟨49,triple 55 123 136⟩,
    ⟨50,triple 19 66 81⟩,
    ⟨51,triple 53 121 143⟩,
    ⟨52,triple 24 50 107⟩,
    ⟨53,triple 58 114 137⟩,
    ⟨54,triple 14 51 109⟩,
    ⟨55,triple 6 54 111⟩,
    ⟨56,triple 30 64 89⟩,
    ⟨58,triple 18 59 92⟩,
    ⟨60,triple 26 52 102⟩,
    ⟨61,triple 70 99 138⟩,
    ⟨62,triple 17 56 98⟩,
    ⟨63,triple 3 63 101⟩
  ]⟩
theorem w23_ok : Real (supp w23) := template_ok _ (by decide +kernel)

def w24 : Template := ⟨(fun i => match i.val with
  | 0 => triple 14 89 136
  | 1 => triple 24 75 148
  | 2 => triple 30 102 126
  | 3 => triple 37 93 119
  | 4 => triple 43 84 143
  | _ => triple 52 78 131
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 13 15 90⟩,
    ⟨2,triple 23 25 76⟩,
    ⟨3,triple 7 32 135⟩,
    ⟨4,triple 29 31 103⟩,
    ⟨6,triple 20 33 116⟩,
    ⟨7,triple 10 39 122⟩,
    ⟨8,triple 36 38 94⟩,
    ⟨9,triple 4 87 95⟩,
    ⟨12,triple 83 115 132⟩,
    ⟨13,triple 88 107 137⟩,
    ⟨14,triple 21 40 110⟩,
    ⟨15,triple 12 41 112⟩,
    ⟨16,triple 42 44 85⟩,
    ⟨17,triple 8 82 91⟩,
    ⟨18,triple 54 142 149⟩,
    ⟨19,triple 5 45 127⟩,
    ⟨23,triple 9 47 120⟩,
    ⟨24,triple 34 46 104⟩,
    ⟨25,triple 6 81 96⟩,
    ⟨28,triple 28 48 108⟩,
    ⟨30,triple 17 49 109⟩,
    ⟨31,triple 50 117 152⟩,
    ⟨32,triple 51 53 79⟩,
    ⟨33,triple 65 129 138⟩,
    ⟨34,triple 22 72 80⟩,
    ⟨36,triple 69 125 133⟩,
    ⟨37,triple 66 123 139⟩,
    ⟨41,triple 74 101 141⟩,
    ⟨44,triple 77 113 134⟩,
    ⟨45,triple 70 118 140⟩,
    ⟨48,triple 35 59 86⟩,
    ⟨49,triple 57 130 144⟩,
    ⟨50,triple 18 67 92⟩,
    ⟨51,triple 55 128 150⟩,
    ⟨53,triple 60 124 145⟩,
    ⟨55,triple 58 121 151⟩,
    ⟨56,triple 26 63 97⟩,
    ⟨57,triple 73 100 147⟩,
    ⟨58,triple 19 61 98⟩,
    ⟨59,triple 11 68 99⟩,
    ⟨60,triple 27 56 105⟩,
    ⟨61,triple 71 111 146⟩,
    ⟨62,triple 16 64 106⟩,
    ⟨63,triple 3 62 114⟩
  ]⟩
theorem w24_ok : Real (supp w24) := template_ok _ (by decide +kernel)

def w25 : Template := ⟨(fun i => match i.val with
  | 0 => triple 17 88 152
  | 1 => triple 30 75 157
  | 2 => triple 33 113 135
  | 3 => triple 40 103 146
  | 4 => triple 49 95 127
  | _ => triple 54 82 139
  ), [
    ⟨0,triple 0 1 2⟩,
    ⟨1,triple 16 18 89⟩,
    ⟨2,triple 29 31 76⟩,
    ⟨3,triple 6 35 143⟩,
    ⟨4,triple 32 34 114⟩,
    ⟨6,triple 24 36 125⟩,
    ⟨7,triple 12 37 132⟩,
    ⟨8,triple 39 41 104⟩,
    ⟨9,triple 43 145 154⟩,
    ⟨10,triple 27 46 112⟩,
    ⟨11,triple 42 144 160⟩,
    ⟨12,triple 102 120 147⟩,
    ⟨14,triple 25 45 117⟩,
    ⟨15,triple 9 44 130⟩,
    ⟨16,triple 48 50 96⟩,
    ⟨17,triple 7 86 98⟩,
    ⟨20,triple 93 123 140⟩,
    ⟨24,triple 4 92 105⟩,
    ⟨25,triple 87 108 155⟩,
    ⟨26,triple 26 52 111⟩,
    ⟨28,triple 94 116 148⟩,
    ⟨29,triple 5 85 115⟩,
    ⟨30,triple 21 51 124⟩,
    ⟨32,triple 53 55 83⟩,
    ⟨33,triple 13 80 90⟩,
    ⟨34,triple 28 68 84⟩,
    ⟨35,triple 14 74 91⟩,
    ⟨36,triple 73 133 141⟩,
    ⟨40,triple 63 138 149⟩,
    ⟨41,triple 61 137 153⟩,
    ⟨43,triple 57 136 158⟩,
    ⟨44,triple 66 134 150⟩,
    ⟨45,triple 64 131 156⟩,
    ⟨46,triple 19 56 128⟩,
    ⟨47,triple 62 129 161⟩,
    ⟨48,triple 47 58 97⟩,
    ⟨49,triple 10 79 99⟩,
    ⟨50,triple 22 71 100⟩,
    ⟨51,triple 15 67 101⟩,
    ⟨52,triple 69 126 142⟩,
    ⟨56,triple 38 59 106⟩,
    ⟨57,triple 8 78 107⟩,
    ⟨58,triple 23 65 109⟩,
    ⟨59,triple 11 72 110⟩,
    ⟨60,triple 81 118 151⟩,
    ⟨61,triple 77 121 159⟩,
    ⟨62,triple 20 60 122⟩,
    ⟨63,triple 3 70 119⟩
  ]⟩
theorem w25_ok : Real (supp w25) := template_ok _ (by decide +kernel)

def bank : List Template := [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25]
theorem all_templates : ∀ w ∈ bank, Real (supp w) := by
  intro w h
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact w0_ok
  · exact w1_ok
  · exact w2_ok
  · exact w3_ok
  · exact w4_ok
  · exact w5_ok
  · exact w6_ok
  · exact w7_ok
  · exact w8_ok
  · exact w9_ok
  · exact w10_ok
  · exact w11_ok
  · exact w12_ok
  · exact w13_ok
  · exact w14_ok
  · exact w15_ok
  · exact w16_ok
  · exact w17_ok
  · exact w18_ok
  · exact w19_ok
  · exact w20_ok
  · exact w21_ok
  · exact w22_ok
  · exact w23_ok
  · exact w24_ok
  · exact w25_ok

#print axioms all_templates
end Words6
